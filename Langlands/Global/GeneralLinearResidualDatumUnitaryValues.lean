import Langlands.Global.GeneralLinearResidualDatumChamberAverage
import Langlands.Global.GeneralLinearResidualDatumOrderedPath
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-! # Comparing inversion numerators with meromorphic Levi continuations -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Filter Topology Set
open scoped CategoryTheory.MonObj Manifold Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open GeneralLinearStandardFamily StandardParabolicFamily
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable {α : Type*} {b : ℕ} {L : Fin b → α}
local notation "Z" => (Fin b → ℂ)

private theorem ordered_component {U : Set Z}
    (hU : ∀ s : Z, Antitone (fun i => (s i).re) → s ∈ U)
    (s : Z) (hs : Antitone (fun i => (s i).re)) : s ∈ connectedComponentIn U 0 := by
  let V := {z : Z | Antitone (fun i => (z i).re)}
  have hc : Convex ℝ V := by
    intro x hx y hy a c ha hc _ i j hij
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hc)
  have hz : 0 ∈ V := fun _ _ _ => le_rfl
  exact hc.isPreconnected.subset_connectedComponentIn hz (fun t ht => hU t ht) hs

private theorem compare_cleared {U D : Set Z} (ho : IsOpen U)
    (hU : ∀ s : Z, Antitone (fun i => (s i).re) → s ∈ U)
    {P R H : Z → ℂ} (hP : Differentiable ℂ P) (hR : DifferentiableOn ℂ R U)
    (hH : IsMeromorphicOn 𝓘(ℂ, Z) H D) {t : Z} (ht : Antitone (fun i => (t i).re))
    (he : ∀ᶠ s in 𝓝 t, R s = P s * H s) {z : Z}
    (hz : Antitone (fun i => (z i).re)) (hD : z ∈ D) : R z = P z * H z := by
  let Ω := connectedComponentIn U 0
  have hΩ : IsOpen Ω := ho.connectedComponentIn
  have hc : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hr := hR.mono (connectedComponentIn_subset U 0)
  obtain ⟨hd,hcl,hh,hl⟩ := isMeromorphicOn_iff.mp hH
  have h₁ : HasLocalDenominators R Ω Ω := by
    intro s hs
    exact ⟨Ω,hΩ,hc,hs,fun _ => 1,R,differentiableOn_const _ ,⟨s,hs,one_ne_zero⟩,hr,
      fun x _ => one_mul _⟩
  have h₂ : HasLocalDenominators (fun x => P x * H x) D Ω := by
    intro s _
    obtain ⟨W,hw,hwc,hs,g,k,hg,hne,hk,hgk⟩ := hl s
    refine ⟨W,hw,hwc.isPreconnected,hs,g,fun x => P x * k x,hg,hne,
      hP.differentiableOn.mul hk,fun x hx => ?_⟩
    rw [mul_left_comm,hgk x hx]
  have hzΩ := ordered_component hU z hz
  exact eq_of_hasLocalDenominators hΩ hc hΩ hd subset_closure (fun x _ => hcl x)
    hr.continuousOn (hP.continuous.continuousOn.mul hh.continuousOn) h₁ h₂
    (ordered_component hU t ht) (he.mono fun _ h _ _ => h) z hzΩ hzΩ hD

attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F (a + 1)
local notation "J" => blockIndex F (a + 1) B
local notation "P₀" => StandardParabolicFamily.P (family F (a + 1)) J
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f

/-- Values on the entire imaginary subspace agree with every Levi continuation. -/
def HasUnitaryValues (φ : AdelicGL F (a + 1) → ℂ) (g : Fin C.l → Z → ℂ) : Prop :=
  ∀ i H, C.HasLeviContinuation φ i H → ∀ z : Z, (∀ j, (z j).re = 0) →
    g i z = H (datumBlockParameter F B z)

variable {C} {φ : AdelicGL F (a + 1) → ℂ} {g R : Fin C.l → (Fin b → ℂ) → ℂ}
    {hc : C.HasCorootChart}

private theorem HasChamberAverage.agreement (h : C.HasChamberAverage φ g) (hb : 0 < b)
    {i : Fin C.l} {H : ComplexCharacterParameter F P₀ → ℂ} (hH : C.HasLeviContinuation φ i H) :
    ∃ t : Z, Antitone (fun j => (t j).re) ∧ ∀ᶠ s in 𝓝 t,
      (∀ j k, j < k → 1 < (s j).re - (s k).re) ∧ g i s = H (datumBlockParameter F B s) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨T,hT⟩ := hH.2.2
  obtain ⟨E,hE⟩ := C.exists_gap_regularAt T
  obtain ⟨X,hX⟩ := (datumSingletonChart d hb).exists_orderedPath (max (max 1 A) E) 1 one_pos
  let u : DatumCentreSpace d := X (b - 1)
  let t := datumCentrePoint d u 0
  have hu (j k : Fin b) (hjk : j < k) : max (max 1 A) E < u.val j - u.val k :=
    (hX.1.1 (b - 1)).1.1 j k hjk (by change j.val < b - 1; omega)
  have ht (j k : Fin b) (hjk : j < k) : max 1 A < (t j).re - (t k).re := by
    simpa [t,datumCentrePoint] using (le_max_left _ _).trans_lt (hu j k hjk)
  have hanti : StrictAnti (fun j => (t j).re) := fun j k hjk =>
    sub_pos.mp (zero_lt_one.trans ((le_max_left _ _).trans_lt (ht j k hjk)))
  refine ⟨t,hanti.antitone,?_⟩
  have hopen := ((fam).rootPresentation J).isOpen_regularParameter_inCoordinates
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 T (datumBlockEquiv F a d hd)
  have hreg := hopen.mem_nhds (x := t) (by
    rw [Set.mem_ofPred_eq, datumBlockEquiv_apply]
    unfold t
    rw [← C.point_centrePoint]
    exact (EisensteinLine.isRegularParameter_add_imaginaryParameter ((fam).rootPresentation J)
      ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
      (fam).maximalSplit.isSplitSubtorus.1 _ _).mpr
        (hE u fun j k hjk => (le_max_right _ _).trans_lt (hu j k hjk)))
  have hg : ∀ᶠ s in 𝓝 t, ∀ j k, j < k → max 1 A < (s j).re - (s k).re := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j < k
    · have hs : ∀ᶠ s in 𝓝 t, max 1 A < (s j).re - (s k).re :=
        (isOpen_lt continuous_const (show Continuous (fun s : Z => (s j).re - (s k).re) by
          fun_prop)).mem_nhds (ht j k hjk)
      exact hs.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hk => (hjk hk).elim
  filter_upwards [hg,hreg] with s hs hr
  exact ⟨fun j k h => (le_max_left _ _).trans_lt (hs j k h),
    (hA s (fun j k h => (le_max_right _ _).trans_lt (hs j k h)) i).trans (hT _ hr).symm⟩

theorem HasChamberAverage.unitaryValues (h : C.HasChamberAverage φ g) (hb : 0 < b)
    (hn : C.IsInversionNumerator hc g L R) : C.HasUnitaryValues φ g := by
  intro i H hH z hz
  obtain ⟨t,ht,he⟩ := h.agreement hb hH
  obtain ⟨U,ho,hU,hR⟩ := hn.1
  obtain ⟨D,hD,hm⟩ := hH.1
  let e := datumBlockEquiv F a d hd
  let P := coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1
  have hP : Differentiable ℂ P := by unfold P coordinateDifferenceProduct; fun_prop
  have hza : Antitone (fun j => (z j).re) := fun j k _ => by simp [hz]
  have hne : P z ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr fun heq => ?_
    simpa [hz] using congrArg Complex.re heq
  have hzd : z ∈ e ⁻¹' D := by
    have hx : z = fun j => ((z j).im : ℂ) * Complex.I := by
      funext j
      exact Complex.ext (by simp [hz]) (by simp)
    rw [hx]
    exact hD ⟨_,(datumBlockParameter_imaginary F B (fun j => (z j).im)).symm⟩
  apply mul_left_cancel₀ hne
  rw [← (hR i).2 z (hU z hza) hne]
  refine compare_cleared ho hU hP (hR i).1 (hm.2 b e) ht ?_ hza hzd
  filter_upwards [he,ho.mem_nhds (hU t ht)] with s hs hu
  have hps : P s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr fun heq => ?_
    have hlt := hs.1 _ _ (mem_dominantPairs.mp (dominantInversions_subset _ _ hp)).1
    rw [← Complex.sub_re,heq,Complex.one_re] at hlt
    exact lt_irrefl _ hlt
  rw [(hR i).2 s hu hps,hs.2]
  rfl

end Langlands.Global.GeneralLinearResidual.DatumGramContour
