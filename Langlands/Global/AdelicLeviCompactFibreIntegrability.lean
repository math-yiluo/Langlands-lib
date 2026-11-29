import Langlands.Global.AdelicSquareIntegrableInducedNormOne
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.EisensteinEvaluationMatrix

/-! # Product integrability for compact families of Levi pairings -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

/-- A pointwise continuous compact family with finite-dimensional span and almost
everywhere integrable fibres is integrable on the product. Every fibre is also
integrable when the compact measure has full support. -/
theorem integrable_compactProduct_of_ae_fibres {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] (dOuter : Measure X) [IsFiniteMeasure dOuter] [dOuter.IsOpenPosMeasure]
    (dInner : Measure Y) [SFinite dInner]
    (V : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ V] (f : X → Y → ℂ)
    (hV : ∀ x, f x ∈ V) (hc : ∀ y, Continuous fun x => f x y)
    (hi : ∀ᵐ x ∂dOuter, Integrable (f x) dInner) :
    (∀ x, Integrable (f x) dInner) ∧ Integrable (fun p : X × Y => f p.1 p.2) (dOuter.prod dInner) := by
  classical
  let W : Submodule ℂ (Y → ℂ) :=
    { carrier := {g | g ∈ V ∧ Integrable g dInner}
      zero_mem' := ⟨V.zero_mem, integrable_zero _ _ _⟩
      add_mem' := fun hg hh => ⟨V.add_mem hg.1 hh.1, hg.2.add hh.2⟩
      smul_mem' := fun a g hg => ⟨V.smul_mem a hg.1, hg.2.smul a⟩ }
  have hWV : W ≤ V := fun _ h => h.1
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
  obtain ⟨points, e, he⟩ := Global.EisensteinJet.exists_evaluationEquiv W.subtype W.injective_subtype
  let c (x : X) (j : Fin (Module.finrank ℂ W)) := f x (points j)
  let b (j : Fin (Module.finrank ℂ W)) : W := e.symm (Pi.single j 1)
  have hCoord (x : X) (hx : f x ∈ W) : (∑ j, c x j • b j) = (⟨f x, hx⟩ : W) := by
    apply e.injective
    simp only [map_sum, map_smul, b, e.apply_symm_apply]
    funext j
    rw [he]
    change (∑ i, c x i • Pi.single i 1) j = c x j
    simp [Pi.single_apply]
  have hRep (y : Y) : (fun x => f x y) = fun x => ∑ j, c x j * (b j : Y → ℂ) y := by
    have hAE : (fun x => f x y) =ᵐ[dOuter] fun x => ∑ j, c x j * (b j : Y → ℂ) y := by
      filter_upwards [hi] with x hx
      have h := congrFun (congrArg Subtype.val (hCoord x ⟨hV x, hx⟩)) y
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using h.symm
    exact Measure.eq_of_ae_eq hAE (hc y)
      (continuous_finsetSum _ fun j _ => (hc (points j)).mul continuous_const)
  have hb (j : Fin (Module.finrank ℂ W)) : Integrable (b j : Y → ℂ) dInner := (b j).property.2
  have hci (j : Fin (Module.finrank ℂ W)) : Integrable (fun x => c x j) dOuter :=
    integrableOn_univ.mp ((hc (points j)).continuousOn.integrableOn_compact isCompact_univ)
  constructor
  · intro x
    have h : f x = fun y => ∑ j, c x j * (b j : Y → ℂ) y := funext fun y => congrFun (hRep y) x
    rw [h]
    exact integrable_finsetSum _ fun j _ => (hb j).const_mul _
  · have h : (fun p : X × Y => f p.1 p.2) =
        fun p => ∑ j, c p.1 j * (b j : Y → ℂ) p.2 := funext fun p => congrFun (hRep p.2) p.1
    rw [h]
    exact integrable_finsetSum _ fun j _ => (hci j).mul_prod (hb j)

end Langlands.Analysis

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] isClosedImmersion_p

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Q" => NormOneRationalQuotient F (fam.M J)
local notation "dK" => compactHaarProbability F G K hKc
local notation "dM" => normOneRationalQuotientHaarMeasure F (fam.M J)
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "I" => fam.squareIntegrablePairingIntegrand K J

/-- For two automorphic functions on the parabolic quotient, absolute convergence
of the pairing for almost every right compact translate implies absolute
convergence of the full identity-slice pairing and of every individual fibre. -/
def LeviCompactFibreIntegrabilityStatement : Prop :=
  IsMaximalCompactSubgroup F G K →
  ∀ φ ψ : Fun, fam.IsAutomorphicOn hsmooth Kinf rho J φ →
    fam.IsAutomorphicOn hsmooth Kinf rho J ψ →
    let f : K × Q → ℂ := I (1 : AdelicGroupPoints F (fam.P J)) φ ψ
    (∀ᵐ k : K ∂dK, Integrable (fun q : Q => f (k, q)) dM) →
    (∀ k : K, Integrable (fun q : Q => f (k, q)) dM) ∧
      Integrable f (fam.squareIntegrablePairingMeasure K hKc J)

set_option maxHeartbeats 1200000 in
theorem leviCompactFibreIntegrability : fam.LeviCompactFibreIntegrabilityStatement J hKc rho hsmooth := by
  classical
  intro hK φ ψ hφ hψ _ hi
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : IsFiniteMeasure dM :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F
      (fam.M J) (fam.isCompatible J).levi.isConnectedReductive
  obtain ⟨Lφ, hLφ, hφL⟩ := hφ.2.1.2.2
  obtain ⟨Lψ, hLψ, hψL⟩ := hψ.2.1.2.2
  obtain ⟨n, kφ, a, ha, -, hdecφ⟩ := exists_maximalCompact_rightTranslate_decomposition
    K hK hφ.2.1.1 hφ.2.2.1 Lφ hLφ hφL
  obtain ⟨m, kψ, b, hb, -, hdecψ⟩ := exists_maximalCompact_rightTranslate_decomposition
    K hK hψ.2.1.1 hψ.2.2.1 Lψ hLψ hψL
  let leviMap := map F (fam.M J) G (fam.l J ≫ fam.p J)
  let x (q : Q) := leviMap (Quotient.out q : normOneSubgroup F (fam.M J)).val
  let f (k : K) (q : Q) := I 1 φ ψ (k, q)
  let basis (ij : Fin n × Fin m) (q : Q) :=
    φ (x q * (kφ ij.1).val) * starRingEnd ℂ (ψ (x q * (kψ ij.2).val))
  let V := Submodule.span ℂ (range basis)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range basis)
  have hVal (k : K) (q : Q) : f k q = φ (x q * k.val) * starRingEnd ℂ (ψ (x q * k.val)) := by
    simp only [f, squareIntegrablePairingIntegrand, x, leviMap, map_one, one_mul,
      map_comp_apply_of_hom]
  have hV (k : K) : f k ∈ V := by
    have hEq : f k = ∑ ij : Fin n × Fin m, (a ij.1 k * starRingEnd ℂ (b ij.2 k)) • basis ij := by
      funext q
      rw [hVal, hdecφ k, hdecψ k, map_sum, Finset.sum_mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [map_mul]
      ring
    rw [hEq]
    exact V.sum_mem fun ij _ => V.smul_mem _ (Submodule.subset_span ⟨ij, rfl⟩)
  have hc (q : Q) : Continuous fun k => f k q := by
    simp only [hVal]
    exact (hφ.2.1.1.comp (continuous_const.mul continuous_subtype_val)).mul
      (Complex.continuous_conj.comp (hψ.2.1.1.comp (continuous_const.mul continuous_subtype_val)))
  exact Analysis.integrable_compactProduct_of_ae_fibres dK dM V f hV hc hi

end Langlands.Global.StandardParabolicFamily
