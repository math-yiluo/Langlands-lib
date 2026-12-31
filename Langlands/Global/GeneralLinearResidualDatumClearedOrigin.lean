import Langlands.Global.GeneralLinearResidualDatumOriginSign

/-! # Testing an adjacent operator by values of cleared scalar integrals -/
noncomputable section
open NumberField Filter Topology Set CategoryTheory AlgebraicGeometry
open scoped Manifold CategoryTheory.MonObj
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable {b : ℕ} {i j : Fin b}
local notation "Z" => (Fin b → ℂ)

private theorem cleared_value (g : Z → ℂ) (hg : Differentiable ℂ g) (hg₀ : g 0 = 0)
    {D : Set Z} {H : Z → ℂ} (hH : IsMeromorphicOn 𝓘(ℂ, Z) H D) (hD : 0 ∈ D)
    {R : ℂ → ℂ} (hR : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ R z)
    (hc : Convex ℝ {x | 0 ≤ (g x).re}) {t : Z} (ht : 0 ≤ (g t).re)
    (he : ∀ᶠ x in 𝓝 t, R (g x) = (g x - 1) * H x) : R 0 = -H 0 := by
  let U := g ⁻¹' {z | AnalyticAt ℂ R z}
  have hu : IsOpen U := (isOpen_analyticAt ℂ R).preimage hg.continuous
  have hU : {x | 0 ≤ (g x).re} ⊆ U := fun x hx => hR _ hx
  let Ω := connectedComponentIn U 0
  have hΩ : IsOpen Ω := hu.connectedComponentIn
  have h0 : 0 ∈ {x | 0 ≤ (g x).re} := by simp [hg₀]
  have hsub : {x | 0 ≤ (g x).re} ⊆ Ω := hc.isPreconnected.subset_connectedComponentIn h0 hU
  have hr : DifferentiableOn ℂ (R ∘ g) Ω := by
    intro x hx
    have ha : AnalyticAt ℂ R (g x) := connectedComponentIn_subset U 0 hx
    exact (ha.differentiableAt.comp x (hg x)).differentiableWithinAt
  obtain ⟨hd,hcl,hh,hl⟩ := isMeromorphicOn_iff.mp hH
  have h₁ : HasLocalDenominators (R ∘ g) Ω Ω := fun x hx =>
    ⟨Ω,hΩ,isPreconnected_connectedComponentIn,hx,fun _ => 1,R ∘ g,
      differentiableOn_const 1,⟨x,hx,one_ne_zero⟩,hr,fun _ _ => one_mul _⟩
  have hP : Differentiable ℂ (fun x => g x - 1) := hg.sub_const _
  have h₂ : HasLocalDenominators (fun x => (g x - 1) * H x) D Ω := by
    intro s _
    obtain ⟨W,hw,hwc,hs,q,k,hq,hne,hk,hqk⟩ := hl s
    refine ⟨W,hw,hwc.isPreconnected,hs,q,fun x => (g x - 1) * k x,hq,hne,
      hP.differentiableOn.mul hk,fun x hx => ?_⟩
    rw [mul_left_comm,hqk x hx]
  have h := eq_of_hasLocalDenominators hΩ isPreconnected_connectedComponentIn hΩ hd
    subset_closure (fun x _ => hcl x) hr.continuousOn (hP.continuous.continuousOn.mul hh.continuousOn)
    h₁ h₂ (hsub (show t ∈ {x | 0 ≤ (g x).re} from ht))
    (he.mono fun _ h _ _ => h) 0 (hsub h0) (hsub h0) hD
  simpa [hg₀] using h

variable (F : Type) [Field F] [NumberField F] (a : ℕ) (d : Fin b → ℕ)
    (hd : ∑ k, (d k + 1) = a + 1)
local notation "N" => (a + 1)
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "E" => datumBlockEquiv F a d hd
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

/-- The continuation of the integral multiplied by the difference minus one
has the original section as its value at zero. -/
def HasClearedSwap (i j : Fin b) (v : Ad → ℂ) : Prop :=
  ∀ p, ∃ R : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ R z) ∧ R 0 = v p ∧
    ∃ A : ℝ, ∀ x : Z, A < (x i).re - (x j).re →
      R (x i - x j) = (x i - x j - 1) * datumPermutationOperator F B (Equiv.swap i j) v x p

variable {F a d hd}

private theorem regular_patch (C : DatumGramContour F a d hd) (hij : i < j) (A T : ℝ) :
    ∃ t : Z, 0 ≤ (t i - t j).re ∧ ∀ᶠ x in 𝓝 t,
      A < (x i).re - (x j).re ∧ (((fam).rootPresentation J)).IsRegularParameter (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) T ((E) x) := by
  have hb : 0 < b := by omega
  obtain ⟨L,hL⟩ := C.exists_gap_regularAt T
  obtain ⟨X,hX⟩ := (datumSingletonChart d hb).exists_orderedPath (max (max 0 A) L) 1 one_pos
  let u : DatumCentreSpace d := X (b - 1)
  let t := datumCentrePoint d u 0
  have hu (k l : Fin b) (hkl : k < l) : max (max 0 A) L < u.val k - u.val l :=
    (hX.1.1 (b - 1)).1.1 k l hkl (by change k.val < b - 1; omega)
  have ht : max 0 A < (t i).re - (t j).re := by
    simpa [t,datumCentrePoint] using (le_max_left _ _).trans_lt (hu i j hij)
  have hopen := (((fam).rootPresentation J)).isOpen_regularParameter_inCoordinates (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) T (E)
  have hreg := hopen.mem_nhds (x := t) (by
    rw [Set.mem_ofPred_eq, datumBlockEquiv_apply]
    unfold t
    rw [← C.point_centrePoint]
    exact (EisensteinLine.isRegularParameter_add_imaginaryParameter ((fam).rootPresentation J) (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) _ _).mpr
      (hL u fun k l hkl => (le_max_right _ _).trans_lt (hu k l hkl)))
  refine ⟨t,by rw [Complex.sub_re]; exact (le_max_left _ _).trans ht.le,?_⟩
  have hg : ∀ᶠ x in 𝓝 t, A < (x i).re - (x j).re :=
    (isOpen_lt continuous_const (show Continuous (fun x : Z => (x i).re - (x j).re) by
      fun_prop)).mem_nhds ((le_max_right _ _).trans_lt ht)
  exact hg.and hreg

theorem HasClearedSwap.neg (C : DatumGramContour F a d hd) (hij : i < j) {v u : Ad → ℂ}
    (h : HasClearedSwap F a d hd i j v)
    (H : HasSlotExpansion F a d hd (Equiv.swap i j) v 0 u) : u = -v := by
  obtain ⟨_,_,_,m,ψ,q,D,_,hD,hq,⟨T,hT'⟩,he⟩ := H
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) (fam).connectedReductive
  funext p
  obtain ⟨R,hR,h₀,A,hA'⟩ := h p
  obtain ⟨t,ht,hreg⟩ := regular_patch C hij A T
  let g := fun x : Z => x i - x j
  have hc : Convex ℝ {x | 0 ≤ (g x).re} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (g x).re at hx
    change 0 ≤ (g y).re at hy
    change 0 ≤ (g (a • x + b • y)).re
    simp only [g,Pi.add_apply,Pi.smul_apply,Complex.sub_re,Complex.add_re,
      Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul] at hx hy ⊢
    nlinarith [mul_nonneg ha hx,mul_nonneg hb hy]
  have hm := MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const hq (fun k => ψ k p)
  have hzero : (0 : Z) ∈ (E) ⁻¹' (⋂ _ : Fin m, D) := by
    rw [mem_preimage,map_zero]
    exact mem_iInter.mpr fun _ => hD ⟨0,map_zero _⟩
  have hv := cleared_value g (by unfold g; fun_prop) (by simp [g])
    (hm.2 b (E)) hzero hR hc ht (by
      filter_upwards [hreg] with x hx
      rw [show g x = x i - x j from rfl,hA' x hx.1,hT' x hx.2]
      simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul])
  rw [h₀] at hv
  simpa only [he,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,neg_neg]
    using (congrArg Neg.neg hv).symm

theorem hasOriginSign_of_cleared [CompactSpace (AdeleQuotient F)] (hij : i < j)
    (h : ∀ (T : ∀ k, CuspidalOperatorRealization F (d k)), (∀ k, IsTrivialOnSplitCentre (T k)) →
      HasCommonDatumClass F T → ∀ v : Ad → ℂ,
      IsCuspidalDatumSection d hd T (v ∘ (adelicHomeomorph F N).symm) →
      HasClearedSwap F a d hd i j v) :
    HasOriginSign F a d hd i j := by
  intro T hT₀ hcommon v hv
  have hs := h T hT₀ hcommon v hv
  obtain ⟨C,hc,_⟩ := exists_datumGramContour_coroot F a d hd hT₀ hv
  let hsm := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F (groupScheme (Fin N) (CommRingCat.of F)) hsm
  have hmem : v ∈ datumSquareForms F a d hd := by
    have hv' := hv.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hT₀ hsm hcalc
    have hev : (v ∘ (adelicHomeomorph F N).symm) ∘ adelicHomeomorph F N = v :=
      funext fun x => congrArg v ((adelicHomeomorph F N).symm_apply_apply x)
    rw [hev] at hv'
    exact hv'
  have hw : Equiv.swap i j ∈ C.weylSlots hc := (C.mem_weylSlots_iff hc _).mpr fun k =>
    congrArg (fun z : PositiveRankCuspidalClass F => z.1) (hcommon (Equiv.swap i j k) k)
  obtain ⟨u,hu⟩ := C.exists_slotImage hc hw hmem (z := 0) (by simp)
  have hex := (C.isSlotImage_iff hc).mp hu
  rwa [← hs.neg C hij hex]

end Langlands.Global.GeneralLinearResidual
