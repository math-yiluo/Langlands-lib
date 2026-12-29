import Langlands.Global.GeneralLinearResidualDatumUnitaryImage
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.ImaginaryIntertwiningExistenceProof
import Langlands.Global.AdelicWeylSetAssociation
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicIntertwiningRepresentativeProof

/-! # The cocycle for pointwise imaginary intertwining images -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K₀" => standardCompactPoints F N
local notation "M" => StandardParabolicFamily.M (family F N) J
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f


local notation "ρ" => MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
local notation "hG₀" => isConnectedReductive_generalLinear F (Fin N)
local notation "Ad" => AdelicGroupPoints F G
local notation "Z" => (Fin b → ℂ)
local notation "B₀" => cuspidalDatumShape d hd
local notation "V" => datumSquareForms F a d hd
local notation "W" => Equiv.Perm (Fin b)
namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)

/-- Imaginary image indexed by a source-to-target block permutation in the Weyl support. -/
def IsSlotImage (w : W) (v : Ad → ℂ) (z : Z) (u : Ad → ℂ) : Prop :=
  w ∈ C.weylSlots hc ∧ C.IsUnitaryImage (C.indexOfSlot hc w) v z u

theorem exists_slotImage {w : W} (hw : w ∈ C.weylSlots hc)
    {v : Ad → ℂ} (hv : v ∈ V) {z : Z} (hz : ∀ j, (z j).re = 0) :
    ∃ u, C.IsSlotImage hc w v z u := by
  obtain ⟨u, hu⟩ := C.exists_unitaryImage (C.indexOfSlot hc w) hv hz
  exact ⟨u, hw, hu⟩

/-- Use the one-term expansion of the identity in block coordinates. -/
theorem slotImage_one {v : Ad → ℂ} (hv : v ∈ V) {z : Z} (hz : ∀ j, (z j).re = 0) :
    C.IsSlotImage hc 1 v z v := by
  let i := C.indexOfSlot hc 1
  have hw : (1 : W) ∈ C.weylSlots hc := (C.mem_weylSlots_iff hc _).mpr fun _ => rfl
  have ho : C.weylOrder hc i = (1 : W).symm :=
    congrArg (fun t : W => t.symm) (C.weylSlot_indexOfSlot hc hw)
  have he := C.weylOrder_class hc i
  rw [ho] at he
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) (fam).connectedReductive
  refine ⟨hw,hz,hv,1,fun _ => v,fun _ _ => 1,Set.univ,
    ⟨fun _ => hv,Set.subset_univ _,fun _ => Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const 1,
      0,?_⟩,fun _ => by simp⟩
  intro lam _ y
  obtain ⟨x,rfl⟩ := (datumBlockEquiv F a d hd).surjective lam
  have h := datumPermutationOperator_eq F B₀ 1 (Q := J) rfl (C.w i) he
    (C.c i) (C.ret i) (C.conjugation i) (C.retract i) v hv.1.1 x
  rw [datumPermutationOperator_one F B₀ v hv.1.1] at h
  rw [datumBlockEquiv_apply]
  simpa using congrFun h.symm y

private theorem parameter_slot {w : W} (hw : w ∈ C.weylSlots hc) (k : Fin C.l) (z : Z) :
    weylParameter ((fam).l J) (C.c (C.indexOfSlot hc w)) (C.ret k) (datumBlockParameter F B₀ z) =
      datumBlockParameter F B₀ (z ∘ w.symm) := by
  let i := C.indexOfSlot hc w
  have he : C.weylOrder hc i = w.symm := congrArg (fun t : W => t.symm) (C.weylSlot_indexOfSlot hc hw)
  rw [← he]
  exact weylParameter_of_block_class F B₀ (C.weylOrder hc i)
    (fun j => congrArg Nat.succ (C.weylOrder_size hc i j)) (C.w i) (C.weylOrder_class hc i)
    (C.c i) (C.ret k) (C.conjugation i) (C.retract k) z

private theorem parameter_product {w t : W} (hw : w ∈ C.weylSlots hc) (ht : t ∈ C.weylSlots hc)
    (hp : t * w ∈ C.weylSlots hc) :
    weylParameter (F := F) ((fam).l J) (C.c (C.indexOfSlot hc (t * w))) (C.ret (C.indexOfSlot hc (t * w))) =
    weylParameter ((fam).l J) (C.c (C.indexOfSlot hc t) ≫ C.c (C.indexOfSlot hc w))
      (C.ret (C.indexOfSlot hc (t * w))) := by
  rw [← weylParameter_comp _ _ _ _ _ _ (C.retract (C.indexOfSlot hc w))]
  apply LinearMap.ext
  intro lam
  obtain ⟨z,rfl⟩ := (datumBlockEquiv F a d hd).surjective lam
  simp only [datumBlockEquiv_apply, LinearMap.comp_apply, C.parameter_slot hc hp,
    C.parameter_slot hc hw, C.parameter_slot hc ht]
  rfl

variable {C hc} {w t : Equiv.Perm (Fin b)}

theorem IsSlotImage.neg {v u : Ad → ℂ} {z : Z} (h : C.IsSlotImage hc w v z u) :
    C.IsSlotImage hc w (-v) z (-u) := by
  obtain ⟨hw,hz,hv,m,ψ,q,D,⟨hψ,hD,hq,R,hR⟩,he⟩ := h
  refine ⟨hw,hz,(V).neg_mem hv,m,fun j => -ψ j,q,D,
    ⟨fun j => (V).neg_mem (hψ j),hD,hq,R,?_⟩,?_⟩
  · intro lam hreg y
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [← hR lam hreg y]
    simp only [IsIwasawaCompact.intertwiningOperator, IsIwasawaCompact.intertwiningIntegral,
      IsIwasawaCompact.intertwiningIntegrand, IsIwasawaCompact.parameterTwist,
      Pi.neg_apply, neg_mul, integral_neg, mul_neg]
  · intro y
    simp only [Pi.neg_apply,he,mul_neg,Finset.sum_neg_distrib]

set_option maxHeartbeats 9800000 in
private theorem comp_eq {v u f g : Ad → ℂ} {z : Z}
    (hs : C.IsSlotImage hc w v z u) (hr : C.IsSlotImage hc t u (z ∘ w.symm) f)
    (hp : C.IsSlotImage hc (t * w) v z g) : g = f := by
  let i := C.indexOfSlot hc w
  let j := C.indexOfSlot hc t
  let k := C.indexOfSlot hc (t * w)
  let hsm := (hG₀).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsm
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hG := (fam).connectedReductive
  have hU := (fam).isUnipotentRadical J
  have hm := (fam).isIso_subgroupMultiplication_levi_radical J
  have hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  have hmax := standardCompactPoints_isMaximalCompact F N
  obtain ⟨μ₁,hμ,hcomp⟩ := wavePacketIwasawaCompatibleMeasureExistence F G P M
    ((fam).U J) ((fam).A J) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
    ((fam).rootPresentation J) hA hT hG hU K₀ hK hmax
  let : μ₁.IsHaarMeasure := hμ
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) hG
  let : FiniteDimensional ℝ (RealCharacterParameter F P) :=
    ImaginaryAxis.finiteDimensional_real (X := rationalCharacters P)
  let n := Module.finrank ℝ (RealCharacterParameter F P)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P := (Module.finBasis ℝ _).equivFun.symm
  let b₀ : ContDiffBump (0 : Fin n → ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  let β := b₀.normed volume
  have hβ : Continuous β ∧ HasCompactSupport β ∧ (∀ x, 0 ≤ β x) ∧ ∫ x, β x = 1 :=
    ⟨b₀.continuous_normed,b₀.hasCompactSupport_normed,b₀.nonneg_normed,b₀.integral_normed⟩
  choose T h using fun r => imaginaryIntertwiningExistence F G P M ((fam).U J) P M ((fam).U J)
    ((fam).A J) ((fam).A J) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
    ((fam).rootPresentation J) hA hT (C.ret r) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
    ((fam).rootPresentation J) hA hT (C.ret r) hG hU hU hm hm (C.retract r) (C.retract r)
    K₀ hK hK ρ hsm hcalc hmax hρ μ₁ μ₁ hcomp hcomp e e β β hβ hβ (C.w r).val (C.c r)
    (C.conjugation r) (measurePreserving_realWeylParameter ((fam).rootPresentation J)
      (C.retract r) (C.conjugation r) e)
  let ν := inducedL2Measure K₀ (hK).isCompact ((fam).l J) μ₁ e β
  let H := inducedHilbertSpace K₀ (hK).isCompact ρ hsm hcalc ((fam).p J) ((fam).iU J)
    ((fam).l J) μ₁ e β
  let res := inducedRestriction K₀ ((fam).p J) ((fam).l J)
  have action (r : Fin C.l) {v₀ v₁ : Ad → ℂ} {z₀ : Z} (h₀ : C.IsUnitaryImage r v₀ z₀ v₁)
      (y : Fin n → ℝ) (hy : imaginaryParameter F P (e y) = datumBlockParameter F B₀ z₀)
      (p : H) (hp : ⇑(p : Lp ℂ 2 ν) =ᵐ[ν] res v₀) :
      ⇑(T r y p : Lp ℂ 2 ν) =ᵐ[ν] res v₁ := by
    obtain ⟨_,hv,m,ψ,q,D,⟨hψ,hD,hq,hR⟩,he⟩ := h₀
    have hact := h r v₀ hv m ψ q D hψ hD hq hR p hp y
    rw [hy, ← funext he] at hact
    exact hact
  have hv := hs.2.2.1
  have hL := inducedRestrictionMemLp F G P M ((fam).U J) ((fam).A J) ((fam).p J) ((fam).iU J)
    ((fam).l J) ((fam).a J) ((fam).rootPresentation J) hA hT (C.ret i) hG hU hm (C.retract i)
    K₀ hK ρ hsm hcalc hmax hρ μ₁ hcomp e β hβ.1 hβ.2.1 hβ.2.2.1 v hv
  let p : H := ⟨hL.toLp _, toLp_mem_inducedHilbertSpace K₀ (hK).isCompact ρ hsm hcalc
    ((fam).p J) ((fam).iU J) ((fam).l J) μ₁ e β hv hL⟩
  obtain ⟨x,hx⟩ : ∃ x, imaginaryParameter F P (e x) = datumBlockParameter F B₀ z := by
    have heq : z = fun j => ((z j).im : ℂ) * Complex.I := by
      funext j
      exact Complex.ext (by simp [hs.2.1]) (by simp)
    rw [heq]
    exact ⟨e.symm _, Eq.trans (congrArg (imaginaryParameter F P) (e.apply_symm_apply _))
      (datumBlockParameter_imaginary F B₀ (fun j => (z j).im)).symm⟩
  let y := e.symm (realWeylParameter ((fam).l J) (C.c i) (C.ret i) (e x))
  have hy : imaginaryParameter F P (e y) = datumBlockParameter F B₀ (z ∘ w.symm) := by
    unfold y i
    rw [LinearEquiv.apply_symm_apply, ← weylParameter_imaginaryParameter, hx,
      C.parameter_slot hc hs.1]
  have hret : weylParameter (F := F) ((fam).l J) (C.c j) (C.ret j) =
      weylParameter ((fam).l J) (C.c j) (C.ret k) := by
    apply LinearMap.ext
    intro lam
    obtain ⟨z₁,rfl⟩ := (datumBlockEquiv F a d hd).surjective lam
    unfold j
    rw [datumBlockEquiv_apply,C.parameter_slot hc hr.1,C.parameter_slot hc hr.1]
  have hj : IsImaginaryIntertwiningOperator hK hK ρ hsm hcalc ((fam).iU J) ((fam).l J)
      ((fam).a J) ((fam).rootPresentation J) hA hT ((fam).iU J) ((fam).l J)
      (C.ret k) (C.w j).val (C.c j) μ₁ μ₁ e e β β (T j) := by
    have h' := h j
    unfold IsImaginaryIntertwiningOperator IsIwasawaCompact.intertwiningOperator at h' ⊢
    rw [hret] at h'
    exact h'
  have hq : T k x p = T j y (T i x p) :=
    map_comp_of_isImaginaryIntertwiningOperator (r := (fam).rootPresentation J)
      (r' := (fam).rootPresentation J) (r'' := (fam).rootPresentation J)
      (hA := hA) (hT := hT) (hA' := hA) (hT' := hT) (hA'' := hA) (hT'' := hT)
      MainTermFamily.intertwiningSquareIntegrableExpansion MainTermFamily.intertwiningCocycle₀
      intertwiningRepresentativeIndependence inducedRestrictionMemLp hG hU hU hU hm hm hm
      (C.retract i) (C.retract k) hmax hρ hcomp hcomp hβ hβ (C.conjugation i)
      (C.conjugation j) (C.conjugation k) (C.parameter_product hc hs.1 hr.1 hp.1)
      (T i) (h i) (T j) hj (T k) (h k) hv p hL.coeFn_toLp x
  have h₁ := action k hp.2 x hx p hL.coeFn_toLp
  have h₂ := action j hr.2 y hy (T i x p) (action i hs.2 x hx p hL.coeFn_toLp)
  rw [hq] at h₁
  exact eq_of_ae_inducedRestriction (μM := μ₁) (e := e) hK hG ((fam).isCompatible J).parabolic hU
    ((fam).isCompatible J).levi hm hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2 hp.2.mem hr.2.mem (h₁.symm.trans h₂)

/-- The second operator uses the coordinates transported by the first permutation. -/
theorem IsSlotImage.comp {v u f : Ad → ℂ} {z : Z}
    (hs : C.IsSlotImage hc w v z u) (hr : C.IsSlotImage hc t u (z ∘ w.symm) f) :
    C.IsSlotImage hc (t * w) v z f := by
  have hw : t * w ∈ C.weylSlots hc := (C.mem_weylSlots_iff hc _).mpr fun j =>
    ((C.mem_weylSlots_iff hc t).mp hr.1 (w j)).trans ((C.mem_weylSlots_iff hc w).mp hs.1 j)
  obtain ⟨g,hp⟩ := C.exists_slotImage hc hw hs.2.2.1 hs.2.1
  rwa [← comp_eq hs hr hp]

theorem IsSlotImage.unique {v u f : Ad → ℂ} {z : Z}
    (h : C.IsSlotImage hc w v z u) (h' : C.IsSlotImage hc w v z f) : u = f := by
  have hg : C.IsSlotImage hc (w * 1) v z u := by rwa [mul_one]
  exact comp_eq (C.slotImage_one hc h.2.2.1 h.2.1) (t := w) h' hg

theorem IsSlotImage.inv {v u : Ad → ℂ} {z : Z} (h : C.IsSlotImage hc w v z u) :
    C.IsSlotImage hc w⁻¹ u (z ∘ w.symm) v := by
  have hi : w⁻¹ ∈ C.weylSlots hc := by
    refine (C.mem_weylSlots_iff hc _).mpr fun j => ?_
    simpa using ((C.mem_weylSlots_iff hc w).mp h.1 (w⁻¹ j)).symm
  obtain ⟨f,hf⟩ := C.exists_slotImage hc hi h.2.mem
    (z := z ∘ w.symm) (fun j => h.2.1 (w.symm j))
  have hg := h.comp hf
  rw [inv_mul_cancel] at hg
  have he := hg.unique (C.slotImage_one hc h.2.2.1 h.2.1)
  rwa [← he]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
