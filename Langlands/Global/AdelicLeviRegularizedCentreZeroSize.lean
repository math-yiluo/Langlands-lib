import Langlands.Global.AdelicLeviCentreSliceDifferential
import Langlands.Global.AdelicLeviRegularizedPairingZeroFactor
import Langlands.Global.AdelicNormOneEnvelopingAdjoint

/-! # The constant-input case of regularized Levi adjunction -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set
open scoped Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Geometry.Manifold Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces Langlands.Analysis.Meromorphic

section Constants

variable {F : Type} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] {d : ℕ}
  (hs : SmoothOfRelativeDimension d M.X.hom) (hcalc : AdelicDifferentialCommutator F M hs)

local notation "SM" => InfinitePlotSmoothFunctions F M
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "W" => smoothModel F d
local notation "IM" => 𝓘(ℝ, W)
local notation "LM" => GroupLieAlgebra IM M∞
local notation "UM" => AdelicEnvelopingAlgebra F M hs
local notation "act" => plotSmoothEnvelopingAction F M hs hcalc
local notation "adj" => adelicEnvelopingAdjoint hs
local notation "word" => adelicDirectionalWordEnveloping hs

private def constantInfiniteTest (a : ℂ) : SM :=
  ⟨fun _ => a, by
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F M hs
    exact (isPlotSmooth_iff_contMDiff F M hs _).mpr contMDiff_const⟩

set_option maxHeartbeats 3700000 in
/-- The archimedean constant line has the scalar adjoint character. -/
private theorem constantInfiniteTest_adjoint (a : UM) :
    ∃ c : ℂ, (∀ t : ℂ, (act a (constantInfiniteTest hs t)).val 1 = c * t) ∧
      ∀ t : ℂ, (act (adj a) (constantInfiniteTest hs t)).val 1 = (starRingEnd ℂ) c * t := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hs
  let := smoothLieGroup F M hs
  let : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  let C := constantInfiniteTest hs 1
  let coeff (u : UM) : ℂ := (act u C).val 1
  have hAdd (u v : UM) : coeff (u + v) = coeff u + coeff v := by
    simp only [coeff, map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  have hSmul (t : ℂ) (u : UM) : coeff (t • u) = t * coeff u := by
    simp only [coeff, map_smul, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hZero : coeff 0 = 0 := by simp [coeff]
  let gen (X : W) : UM := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : LM))
  have hgen (X : W) : act (gen X) C = 0 := by
    dsimp only [gen]
    rw [plotSmoothEnvelopingAction_generator, complexPlotSmoothLieAction_tmul,
      LinearMap.smul_apply, one_smul]
    apply Subtype.ext
    funext g
    rw [plotSmoothDifferential_apply]
    change mvfderiv IM (fun _ : M∞ => (1 : ℂ)) 1 X = 0
    rw [mvfderiv_const]
    rfl
  have hword (w : List W) : act (word w) C = if w = [] then C else 0 := by
    induction w with
    | nil =>
      change act 1 C = _
      simp only [map_one, Module.End.one_apply, ite_true]
    | cons X u ih =>
      change act (gen X * word u) C = _
      rw [map_mul, Module.End.mul_apply, ih]
      by_cases h : u = []
      · rw [ite_eq_left h, hgen, ite_eq_right (List.cons_ne_nil _ _)]
      · rw [ite_eq_right h, map_zero, ite_eq_right (List.cons_ne_nil _ _)]
  have hw (w : List W) (hne : w ≠ []) : coeff (word w) = 0 := by
    simp only [coeff, hword, ite_eq_right hne, Submodule.coe_zero, Pi.zero_apply]
  have hnil : coeff (word ([] : List W)) = 1 := by
    change (act 1 C).val 1 = 1
    rw [map_one, Module.End.one_apply]
    rfl
  have hc : coeff (adj a) = (starRingEnd ℂ) (coeff a) := by
    have ha : a ∈ Submodule.span ℂ (range word) := by
      rw [span_adelicDirectionalWordEnveloping]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, rfl⟩ := hu
      rw [adelicEnvelopingAdjoint_word, hSmul]
      by_cases h : w = []
      · subst w
        simp only [List.reverse_nil, List.length_nil, pow_zero, hnil, mul_one, map_one]
      · have hr : w.reverse ≠ [] := by
          intro he
          apply h
          simpa using congrArg List.reverse he
        rw [hw w h, hw w.reverse hr, mul_zero, map_zero]
    | zero => rw [map_zero, hZero, map_zero]
    | add u v _ _ hu hv => rw [map_add, hAdd, hAdd, hu, hv, map_add]
    | smul t u _ hu => rw [map_smulₛₗ, hSmul, hSmul, hu, map_mul]
  have hval (u : UM) (t : ℂ) : (act u (constantInfiniteTest hs t)).val 1 = coeff u * t := by
    have hC : constantInfiniteTest hs t = t • C := by
      apply Subtype.ext
      funext y
      exact (mul_one t).symm
    rw [hC, map_smul]
    exact mul_comm _ _
  exact ⟨coeff a, hval a, fun t => hc ▸ hval (adj a) t⟩

private theorem HasLeviCentreLeftAction.eq_const_mul {A : Type*} [Group A] [Subsingleton A]
    {j : M∞ →* A} {z : AdelicEnvelopingCenter F M hs} {f f' : A → ℂ}
    {c : ℂ} (hc : ∀ t : ℂ, (act z.val (constantInfiniteTest hs t)).val 1 = c * t)
    (h : HasLeviCentreLeftAction hs hcalc j z f f') : f' = fun x => c * f x := by
  funext x
  obtain ⟨hf, hx⟩ := h x
  have he : (⟨fun m => f (j m * x), hf⟩ : SM) = constantInfiniteTest hs (f x) := by
    apply Subtype.ext
    funext m
    exact congrArg f (Subsingleton.elim (j m * x) x)
  change f' x = (act z.val ⟨_, hf⟩).val 1 at hx
  rw [he, hc] at hx
  exact hx

end Constants

section Levi

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (P : Finset (characterLattice T))

local notation "Points" => AdelicGroupPoints F G
local notation "M" => Standard.leviScheme i ν (P : Set (characterLattice T))
local notation "Q" => Standard.parabolicScheme i ν (P : Set (characterLattice T))
local notation "j" => Standard.leviToParabolic i ν (P : Set (characterLattice T)) ≫
  Standard.parabolicHom i ν (P : Set (characterLattice T))
local notation "j∞" => (map F M G j).toMonoidHom.comp (ofInfinite F M).toMonoidHom

set_option maxHeartbeats 4500000 in
/-- On a singleton ambient adelic group the two twisted kernels agree
pointwise, by the scalar adjoint character of the constant line. -/
theorem eq_regularizedLeviCentre_of_subsingleton [Subsingleton Points]
    (μM : Measure (AdelicGroupPoints F M))
    (Tp : V T) {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Q)
    (β : (Fin n → ℝ) → ℝ) (x x' : ComplexCharacterParameter F Q)
    [IsAffine (M).X.left] {dM : ℕ} (hs : SmoothOfRelativeDimension dM (M).X.hom)
    (hcalc : AdelicDifferentialCommutator F M hs) (z : AdelicEnvelopingCenter F M hs)
    {φ ψ φ' ψ' : Points → ℂ}
    (hz : HasLeviCentreLeftAction hs hcalc j∞ z φ φ')
    (hz' : HasLeviCentreLeftAction hs hcalc j∞ (adelicCenterAdjoint hs z) ψ ψ')
    {v v' : ℂ}
    (hv : HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' φ' ψ 0 v)
    (hv' : HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' φ ψ' 0 v') :
    v = v' := by
  obtain ⟨c, hc, hc'⟩ := constantInfiniteTest_adjoint hs hcalc z.val
  have hφ := HasLeviCentreLeftAction.eq_const_mul hs hcalc hc hz
  have hψ := HasLeviCentreLeftAction.eq_const_mul hs hcalc hc' hz'
  have hTrunc (R : Finset (characterLattice T)) (r : ℂ) (u : Points → ℂ) (g : Points) :
      relativeTruncation hG hi D hK hρ R Tp (fun y => r * u y) g =
        r * relativeTruncation hG hi D hK hρ R Tp u g := by
    unfold relativeTruncation ArthurTruncation.constantTerm AdelicGroupPoints.subgroupConstantTerm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp_rw [integral_const_mul, mul_assoc r]
    rw [tsum_mul_left]
    ring
  have he (R : Finset (characterLattice T)) (om : V T →ₗ[ℝ] ℂ) (k : K) (m : AdelicGroupPoints F M) :
      leviTwistedPairingIntegrand hG hi D hK hρ R P Tp e β x x' om φ' ψ k m =
        leviTwistedPairingIntegrand hG hi D hK hρ R P Tp e β x x' om φ ψ' k m := by
    unfold leviTwistedPairingIntegrand
    rw [hφ, hψ, hTrunc, hTrunc, map_mul]
    simp only [starRingEnd_apply, star_star]
    ring
  have hHeight (a : Points) : height hi hK hρ a = 0 := by
    rw [Subsingleton.elim a (1 : Points), height, hK.height_of_mem K.one_mem]
    apply (isPerfPair_of_isSplitTorus hi.isSplitSubtorus.1).bijective_right.injective
    apply LinearMap.ext
    intro χ
    obtain ⟨χ₀, rfl⟩ := hρ.surjective χ
    change pair T (restrictToTorus F i ν ∅ χ₀) (toA0 hi.isSplitSubtorus.1 hρ 0) =
      pair T (restrictToTorus F i ν ∅ χ₀) 0
    rw [pair_toA0, map_zero, map_zero]
  let Ω := V T →ₗ[ℝ] ℂ
  let : Module.Free ℂ Ω := Module.Free.of_divisionRing ℂ Ω
  let Ftw (u w : Points → ℂ) := leviTwistedTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' u w
  have hConstant (u w : Points → ℂ) (om : Ω) : Ftw u w om = Ftw u w 0 := by
    simp only [Ftw, leviTwistedTruncatedInnerProduct, leviTwistedPairingIntegrand, hHeight,
      map_zero, sub_zero, Complex.exp_zero, mul_one]
  have hEq : Ftw φ' ψ 0 = Ftw φ ψ' 0 := by
    simp only [Ftw, leviTwistedTruncatedInnerProduct, he]
  let : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  let : FiniteDimensional ℂ Ω := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let m := Module.finrank ℂ Ω
  let chart : (Fin m → ℂ) ≃ₗ[ℂ] Ω := (Module.finBasis ℂ Ω).equivFun.symm
  have hValue {u w : Points → ℂ} {b : ℂ}
      (h : HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ P μM Tp e β x x' u w 0 b) :
      b = Ftw u w 0 := by
    obtain ⟨C, U, W, hC, hU, hval, hWo, hWne, hAgree⟩ := h
    have hMer : IsMeromorphicInCoordinatesOn (fun _ : Ω => Ftw u w 0) univ :=
      isMeromorphicInCoordinatesOn_univ (fun _ _ => differentiable_const _)
    have hne : (chart ⁻¹' W).Nonempty := hWne.preimage chart.surjective
    exact hval.symm.trans (hC.eqOn_of_eqOn_open hMer chart (hWo m chart) hne
      (fun z hz => (hAgree (chart z) hz.1).2.trans (hConstant u w _)) ⟨hU, trivial⟩)
  exact (hValue hv).trans (hEq.trans (hValue hv').symm)

end Levi

end Langlands.Global
