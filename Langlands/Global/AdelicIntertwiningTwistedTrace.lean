import Langlands.Global.AdelicIntertwiningLineTrace
import Langlands.Global.AdelicEisensteinLineContinuation
import Langlands.Global.GeneralLinearResidualBlockSwapSeparatingPoints

/-! # Restriction of translated intertwining expansions and their integrals -/

noncomputable section

universe u
open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic
open Langlands.Global.CuspidalPairEisenstein

/-- The trace is preserved under linear tests on a finite-dimensional family. -/
theorem HasMeromorphicLineTrace.of_separating {W X : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (e : X → Module.Dual ℂ W)
    (hsep : ∀ w : W, (∀ x, e x w = 0) → w = 0) {f : ℂ → W} {S : Set ℂ}
    (hx : ∀ x, HasMeromorphicLineTrace (fun z => e x (f z)) (fun z => e x (f z)) S)
    (ℓ : Module.Dual ℂ W) :
    HasMeromorphicLineTrace (fun z => ℓ (f z)) (fun z => ℓ (f z)) S := by
  obtain ⟨m, x, a, rfl⟩ := exists_sum_eq_of_separating e hsep ℓ
  choose σ M hMm hMeq hMp using fun j => hx (x j)
  have hmul : ∀ j, Meromorphic (fun z => a j * M j z) := fun j y =>
    (MeromorphicAt.const (a j) y).mul (hMm j y)
  refine ⟨∑ j, |σ j|, fun z => ∑ j, a j * M j z,
    fun y => MeromorphicAt.fun_sum fun j _ => hmul j y, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hMeq j z (lt_re_of_sum_abs_lt σ hz j)]
  · exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hMp j z hz).1
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hMp j z hz).2]

/-- Integrating a finite expansion against a weight preserves its prescribed values.
Only absolute integrability of each weighted vector is needed. -/
theorem HasMeromorphicLineTrace.integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k : ℕ} (a : Fin k → ℂ → ℂ) (ψ : Fin k → X → ℂ) (b : X → ℂ)
    (hint : ∀ i, Integrable (fun x => ψ i x * b x) μ) {S : Set ℂ}
    (h : ∀ x, HasMeromorphicLineTrace (fun z => ∑ i, a i z * ψ i x)
      (fun z => ∑ i, a i z * ψ i x) S) :
    HasMeromorphicLineTrace (fun z => ∫ x, (∑ i, a i z * ψ i x) * b x ∂μ)
      (fun z => ∫ x, (∑ i, a i z * ψ i x) * b x ∂μ) S := by
  let W := Submodule.span ℂ (Set.range ψ)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  have hW (w : W) : Integrable (fun x => w.val x * b x) μ := by
    refine Submodule.span_induction (p := fun f _ => Integrable (fun x => f x * b x) μ)
      ?_ ?_ ?_ ?_ w.property
    · rintro _ ⟨i, rfl⟩
      exact hint i
    · simp
    · intro f g _ _ hf hg
      exact (hf.add hg).congr (Eventually.of_forall fun x => (add_mul (f x) _ _).symm)
    · intro c f _ hf
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hf.const_mul c
  let L : Module.Dual ℂ W :=
    { toFun := fun w => ∫ x, w.val x * b x ∂μ
      map_add' := fun f g => by
        simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using integral_add (hW f) (hW g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  let e (x : X) := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp W.subtype
  let f (z : ℂ) : W := ⟨fun x => ∑ i, a i z * ψ i x, by
    have he : (fun x => ∑ i, a i z * ψ i x) = ∑ i, a i z • ψ i := by
      ext x
      simp [Finset.sum_apply]
    rw [he]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (mem_range_self i))⟩
  exact HasMeromorphicLineTrace.of_separating e (fun w hw => Subtype.ext (funext hw)) (f := f) h L

end Langlands.Analysis.Meromorphic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
open Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- The finite expansion for a section twisted by the imaginary parameter `i y`,
restricted to the line `z • v` and evaluated where target heights are trivial. -/
def translatedIntertwiningExpansion {k : ℕ} (ψ : Fin k → AdelicGroupPoints F G → ℂ)
    (a : Fin k → ComplexCharacterParameter F P → ℂ) (v : ComplexCharacterParameter F P)
    (y : RealCharacterParameter F P) (z : ℂ) (g : AdelicGroupPoints F G) : ℂ :=
  ∑ i, a i (z • v + imaginaryParameter F P y) * ψ i g

set_option maxHeartbeats 1000000 in
/-- At points with trivial target heights, translating the expansion by the source twist
recovers the original intertwining operator far to the right and its holomorphic trace
at every parameter in the translated domain. -/
theorem translatedIntertwiningExpansion_trace
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) (l' : M' ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmul : IsIso (subgroupMultiplication l' iV))
    (hπ : l' ≫ π' = 𝟙 M') (hw : IsWeylConjugation p l q l' w c)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    (φ : AdelicGroupPoints F G → ℂ) (hKmax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho)
    (hφ : IsAutomorphicFunctionOn F G hs hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (v : ComplexCharacterParameter F P) (hv : IsTransverseRegularParameterLine r hA hT v)
    (φ₀ : AdelicGroupPoints F G → ℂ) (y : RealCharacterParameter F P)
    (htw : ∀ g, φ g = φ₀ g * hK.heightPower (imaginaryParameter F P y) g)
    {k : ℕ} (ψ : Fin k → AdelicGroupPoints F G → ℂ)
    (b : Fin k → ComplexCharacterParameter F P → ℂ) {D : Set (ComplexCharacterParameter F P)}
    (hb : ∀ i, IsMeromorphicInCoordinatesOn (b i) D)
    (R : ℝ) (hR : ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
      hK.intertwiningOperator hK' iU l iV c π' w φ₀ lam g = ∑ i, b i lam * ψ i g)
    (S : Set ℂ) (hS : ∀ z ∈ S, z • v + imaginaryParameter F P y ∈ D) :
    ∃ σ : ℝ, ∀ g, (∀ ν, hK'.heightPower ν g = 1) →
      (∀ z : ℂ, σ < z.re → translatedIntertwiningExpansion ψ b v y z g =
        hK.intertwiningOperator hK' iU l iV c π' w φ (z • v) g) ∧
      HasMeromorphicLineTrace (fun z => translatedIntertwiningExpansion ψ b v y z g)
        (fun z => translatedIntertwiningExpansion ψ b v y z g) S := by
  obtain ⟨σ, hσ⟩ := hv.2 R
  refine ⟨σ, fun g hg => ?_⟩
  let H (lam : ComplexCharacterParameter F P) := ∑ i, b i lam * ψ i g
  let shift := imaginaryParameter F P y
  have he (lam : ComplexCharacterParameter F P) (hlam : r.IsRegularParameter hA hT R lam) :
      H (lam + shift) = hK.intertwiningOperator hK' iU l iV c π' w φ lam g := by
    have hl := (EisensteinLine.isRegularParameter_add_imaginaryParameter r hA hT lam y).mpr hlam
    change (∑ i, b i (lam + imaginaryParameter F P y) * ψ i g) = _
    rw [← hR _ hl]
    have heq : hK.parameterTwist φ₀ (lam + imaginaryParameter F P y) = hK.parameterTwist φ lam := by
      funext x
      simp only [IsIwasawaCompact.parameterTwist, htw, IsIwasawaCompact.heightPower,
        map_add, LinearMap.add_apply, Complex.exp_add]
      ring
    simp only [IsIwasawaCompact.intertwiningOperator, hg, one_mul,
      IsIwasawaCompact.intertwiningIntegral, IsIwasawaCompact.intertwiningIntegrand, heq]
  have hright := fun z hz => he (z • v) (hσ z hz)
  refine ⟨hright, ?_⟩
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := EisensteinLine.finiteDimensional_parameters r hG
  obtain ⟨E, hH, hDE⟩ : ∃ E, IsMeromorphicInCoordinatesOn H E ∧ D ⊆ E := by
    rcases isEmpty_or_nonempty (Fin k) with hempty | hne
    · refine ⟨univ, ?_, subset_univ _⟩
      simpa [H] using (isMeromorphicInCoordinatesOn_const (X := ComplexCharacterParameter F P) (0 : ℂ))
    have hD := (hb (Classical.choice hne)).isOpenDenseInCoordinates
    exact ⟨D, isMeromorphicInCoordinatesOn_sum' Finset.univ (h := fun j lam => b j lam * ψ j g)
      hD (fun j _ => (hb j).mul_const' hD (ψ j g)), Subset.rfl⟩
  obtain ⟨s, Mline, hm, heq, hval⟩ := intertwiningOperator_lineTrace r hA hT q iV l' π' w c
    hG hU hQ hV hl' hmul hπ hw hK hK' rho hs hcalc φ hKmax hrho hφ v hv g
    (hH.comp_add_const shift) R he
  exact ⟨max s σ, Mline, hm, fun z hz => (heq z ((le_max_left _ _).trans_lt hz)).trans
    (hright z ((le_max_right _ _).trans_lt hz)).symm, fun z hz => hval z (hDE (hS z hz))⟩

end Langlands.Global
