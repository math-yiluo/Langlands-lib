import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicTruncationAffineDenominators
import Langlands.Analysis.SeveralComplex.MeromorphicDomainExtension

/-! # Generic holomorphy of Eisenstein series on the imaginary parameter space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic ImaginaryAxis

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "GA" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F P
local notation "RealParam" => RealCharacterParameter F P

/-- An ordinary Eisenstein series has a pointwise meromorphic continuation whose
holomorphy domain meets the imaginary parameters in an open dense set. -/
def EisensteinGenericImaginaryContinuationStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
      ∀ φ : GA → ℂ,
        IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
          (K.comap (ofInfinite F G).toMonoidHom) rho φ →
        ∃ (E : Param → GA → ℂ) (D : Set Param),
          (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) ∧
          (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) ∧
          ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam),
            IsOpen ((imaginaryParameter F P ∘ e) ⁻¹' D) ∧ Dense ((imaginaryParameter F P ∘ e) ⁻¹' D)

set_option maxHeartbeats 3700000 in
theorem eisensteinGenericImaginaryContinuation :
    EisensteinGenericImaginaryContinuationStatement iU r hA hT hK := by
  classical
  intro hG hU N d rho hN hρ hsmooth hcalc hKmax φ hφ
  obtain ⟨E, D, R, hR, hE⟩ := exists_glued_eisensteinContinuation (iU := iU) r hA hT hK
    eisensteinMeromorphicContinuation hG hU rho hN hρ hsmooth hcalc hKmax φ hφ
  let : FiniteDimensional ℂ Param := (hE 1).1
  let : FiniteDimensional ℝ RealParam := finiteDimensional_real (X := rationalCharacters P)
  let n := Module.finrank ℝ RealParam
  let e : (Fin n → ℂ) ≃ₗ[ℂ] Param := complexCoordinates (X := rationalCharacters P)
  let eR : (Fin n → ℝ) ≃ₗ[ℝ] RealParam := realCoordinates (X := rationalCharacters P)
  have he (x : Fin n → ℝ) : e (imaginarySlice x) = imaginaryParameter F P (eR x) :=
    complexCoordinates_imaginarySlice x
  have hlocal := eisensteinJointRootHyperplane F G P M U A p iU l a r hA hT hG hU
    K hK rho hsmooth hcalc φ hKmax hρ hφ E D hE ⟨R, hR⟩ n e
  rcases eq_empty_or_nonempty r.unipotentRoots with hRoots | ⟨α, hα⟩
  · have hreg (lam : Param) : r.IsRegularParameter hA hT R lam := by
      intro β hβ
      rw [hRoots] at hβ
      exact hβ.elim
    obtain ⟨E', D', hAll, -, hm, hEq, -⟩ := exists_isMeromorphicInCoordinatesOn_extension
      E D hE univ univ (by
        intro lam _
        obtain ⟨S, k, W, H, hS, -, hWo, hlam, -, hH, -, hEq⟩ := hlocal (e.symm lam)
        have hEmpty : S = ∅ := by
          apply Finset.coe_eq_empty.mp
          rw [hRoots] at hS
          exact subset_empty_iff.mp hS
        refine ⟨n, e, W, hWo, hlam, subset_univ _, fun g => ⟨fun z => H z g, hH g, ?_⟩⟩
        intro z hz hDz
        simpa only [hEmpty, Finset.prod_empty, one_pow, one_mul] using hEq g z hz hDz)
    have hD' : D' = univ := eq_univ_of_univ_subset hAll
    refine ⟨E', D', hm, ⟨R, fun lam _ => ?_⟩, fun {_} _ => ?_⟩
    · funext g
      have hcont : Continuous fun z : Fin n → ℂ => E' (e z) g := by
        apply continuousOn_univ.mp
        have h := (hm g).2 n e
        rw [hD', preimage_univ] at h
        exact (differentiableOn_of_isHolomorphicOn h.2.2.1).continuousOn
      have hs := continuous_eisensteinSeries_of_unipotentRoots_eq_empty (iU := iU) r hA hT hK
        eisensteinAbsoluteConvergence hRoots hG hU rho hsmooth hcalc hKmax hρ φ hφ e g
      have heq := hcont.ext_on ((hE g).2 n e).2.1 hs (fun z hz => by
        change E' (e z) g = hK.eisensteinSeries φ (e z) g
        rw [hEq _ hz, hR _ (hreg _)])
      simpa only [e.apply_symm_apply] using congrFun heq (e.symm lam)
    · simp [hD']
  · let R₀ := max R 1
    let O : Set Param := {lam | r.realRootFunctional hA hT α (parameterRealPart F P lam) < R₀}
    have hO (m : ℕ) (f : (Fin m → ℂ) ≃ₗ[ℂ] Param) : IsOpen (f ⁻¹' O) :=
      isOpen_preimage_regularityForm_lt r hA hT α R₀ f
    have hOi (x : Fin n → ℝ) : e (imaginarySlice x) ∈ O := by
      change r.realRootFunctional hA hT α (parameterRealPart F P (e (imaginarySlice x))) < R₀
      rw [he, realRootFunctional_parameterRealPart_imaginaryParameter]
      exact zero_lt_one.trans_le (le_max_right _ _)
    have hpatch (x : Fin n → ℝ) : ∃ V : Set (Fin n → ℂ),
        IsOpen V ∧ V ⊆ e ⁻¹' O ∧ x ∈ closure (imaginarySlice ⁻¹' V) ∧
          ∀ g, ∃ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f V ∧
            ∀ z ∈ V, e z ∈ D → f z = E (e z) g := by
      obtain ⟨S, k, W, H, -, hS, hWo, hxW, -, hH, -, hEq⟩ := hlocal (imaginarySlice x)
      let ℓ (β : S) := (r.rootFunctional hA hT β.val).comp e.toLinearMap
      let b (β : S) := -ℓ β (imaginarySlice x)
      have hne (β : S) : ∃ y : Fin n → ℝ, ℓ β (imaginarySlice y) + b β ≠ 0 := by
        by_cases hb : b β = 0
        · have hℓ : ∃ y : RealParam, r.realRootFunctional hA hT β.val y ≠ 0 := by
            by_contra! hz
            exact hS β.val β.property (LinearMap.ext hz)
          obtain ⟨y, hy⟩ := hℓ
          refine ⟨eR.symm y, ?_⟩
          rw [hb, add_zero]
          change r.rootFunctional hA hT β.val (e (imaginarySlice (eR.symm y))) ≠ 0
          rw [he, eR.apply_symm_apply]
          change r.rootFunctional hA hT β.val
            (AlgebraTensorModule.map (LinearMap.toSpanSingleton ℝ ℂ Complex.I) LinearMap.id y) ≠ 0
          rw [map_I_eq_smul_complexify, map_smul, rootFunctional_complexify, smul_eq_mul]
          exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
        · have hz : imaginarySlice (0 : Fin n → ℝ) = 0 := by ext j; simp [imaginarySlice]
          exact ⟨0, by simpa only [hz, map_zero, zero_add] using hb⟩
      let B := affineNonzeroRegion ℓ b
      obtain ⟨hBo, -, -, hBd⟩ := affineNonzeroRegion_open_dense ℓ b hne
      let V := (W ∩ e ⁻¹' O) ∩ B
      let Q (z : Fin n → ℂ) := (∏ β : S, (ℓ β z + b β)) ^ k
      have hProd : Differentiable ℂ (fun z => ∏ β : S, (ℓ β z + b β)) := by
        intro z
        have hDiff (β : S) := (ℓ β).toContinuousLinearMap.differentiable.add_const (b β)
        exact (HasFDerivAt.finsetProd (u := Finset.univ) (x := z)
          (fun β _ => (hDiff β).differentiableAt.hasFDerivAt)).differentiableAt
      have hQ : Differentiable ℂ Q := hProd.pow k
      have hQne (z : Fin n → ℂ) (hz : z ∈ V) : Q z ≠ 0 :=
        pow_ne_zero k (Finset.prod_ne_zero_iff.mpr fun β _ => hz.2 β)
      refine ⟨V, (hWo.inter (hO n e)).inter hBo, fun z hz => hz.1.2, ?_, ?_⟩
      · exact hBd.open_subset_closure_inter ((hWo.inter (hO n e)).preimage continuous_imaginarySlice)
          (show x ∈ imaginarySlice ⁻¹' (W ∩ e ⁻¹' O) from ⟨hxW, hOi x⟩)
      · intro g
        refine ⟨fun z => H z g / Q z, ?_, fun z hz hDz => ?_⟩
        · simp_rw [div_eq_mul_inv]
          exact ((hH g).mono (fun z (hz : z ∈ V) => hz.1.1)).mul (hQ.differentiableOn.inv hQne)
        · have hQE : Q z = (∏ β ∈ S, r.rootFunctional hA hT β (e z - e (imaginarySlice x))) ^ k := by
            simp only [Q, ℓ, b, LinearMap.comp_apply, LinearEquiv.coe_coe, ← sub_eq_add_neg, ← map_sub]
            exact congrArg (· ^ k) (Finset.prod_coe_sort S
              (fun β => r.rootFunctional hA hT β (e (z - imaginarySlice x))))
          change H z g / Q z = E (e z) g
          rw [hEq g z hz.1.1 hDz, ← hQE, mul_div_cancel_left₀ _ (hQne z hz)]
    choose V hVo hVO hVd hVeq using hpatch
    let Z := e '' ⋃ x, V x
    obtain ⟨E', D', hZ, -, hM, hEq, -⟩ := exists_isMeromorphicInCoordinatesOn_extension
      E D hE O Z (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x, hx⟩ := mem_iUnion.mp hz
        refine ⟨n, e, V x, hVo x, by simpa using hx, ?_, hVeq x⟩
        rintro _ ⟨u, hu, rfl⟩
        exact hVO x hu)
    let D₀ := D' ∩ (D ∪ O)
    let E₀ : Param → GA → ℂ := fun lam =>
      if r.IsRegularParameter hA hT R₀ lam then hK.eisensteinSeries φ lam else E' lam
    have hM₀ (g : GA) : IsMeromorphicInCoordinatesOn (fun lam => E₀ lam g) D₀ := by
      refine (hM g).congr_mono ((hM g).isOpenDenseInCoordinates.inter
        ((hE g).isOpenDenseInCoordinates.union_isOpen hO)) inter_subset_left ?_
      rintro lam ⟨hD', hDO⟩
      change (if r.IsRegularParameter hA hT R₀ lam then hK.eisensteinSeries φ lam else E' lam) g = _
      by_cases hReg : r.IsRegularParameter hA hT R₀ lam
      · have hD : lam ∈ D := hDO.resolve_right fun h => lt_asymm (hReg α hα) h
        rw [ite_eq_left hReg]
        exact (congrFun ((hEq lam hD).trans
          (hR lam (isRegularParameter_mono r hA hT (le_max_left _ _) hReg))) g).symm
      · exact congrFun (ite_eq_right hReg) g
    have htrace : Dense (imaginarySlice ⁻¹' (e ⁻¹' D₀)) := by
      intro x
      apply closure_mono _ (hVd x)
      intro y hy
      exact ⟨hZ ⟨_, mem_iUnion.2 ⟨x, hy⟩, rfl⟩, Or.inr (hVO x hy)⟩
    have htraceOpen : IsOpen (imaginarySlice ⁻¹' (e ⁻¹' D₀)) :=
      (((hM₀ 1).2 n e).1).preimage continuous_imaginarySlice
    refine ⟨E₀, D₀, hM₀, ⟨R₀, fun _ h => ite_eq_left h⟩, fun {m} e' => ?_⟩
    let B := (e'.trans eR.symm).toContinuousLinearEquiv
    have hB : (imaginaryParameter F P ∘ e') ⁻¹' D₀ = B ⁻¹' (imaginarySlice ⁻¹' (e ⁻¹' D₀)) := by
      ext y
      change imaginaryParameter F P (e' y) ∈ D₀ ↔ e (imaginarySlice (eR.symm (e' y))) ∈ D₀
      rw [he, eR.apply_symm_apply]
    rw [hB]
    exact ⟨htraceOpen.preimage B.continuous, htrace.preimage B.isOpenMap⟩

end Langlands.Global
