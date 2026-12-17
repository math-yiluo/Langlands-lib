import Langlands.Covering.KazhdanPatterson.KPRankTwoConvolutionCoordinates
import Langlands.Global.AdelicInducedConvolutionCompact
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
open Langlands.Global.InducedInnerProductIntegrable
open scoped Classical

private theorem finite_span_of_finite_rows {X Y I : Type*} (v : I → X → ℂ) (rows : Y → I → ℂ)
    (h : (range rows).Finite) (hr : ∀ x, ∃ y c, ∀ i, v i x = c * rows y i) :
    FiniteDimensional ℂ (Submodule.span ℂ (range v)) := by
  let := h.fintype
  choose y c he using hr
  let T : (range rows → ℂ) →ₗ[ℂ] (X → ℂ) :=
    LinearMap.pi fun x => c x • LinearMap.proj (⟨rows (y x), mem_range_self _⟩ : range rows)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨fun z => z.val i, funext fun x => (he x i).symm⟩

variable {F : Type} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {Γ : Type*} [CommGroup Γ]
local notation "H" => AdelicGroupPoints F G
local notation "Q" => AdelicGroupPoints F P
local notation "δ" => parameterPower F P (halfModulusParameter F P)

/-- A continuous lift of the determinant on the compact subgroup through
parabolic points, in a possibly conjugated compact subgroup. -/
structure CompactDeterminantLift (p : P ⟶ G) (K : Subgroup H) (det : H →* Γ) where
  b : H
  d : K → Q
  hd : Continuous d
  h1 : d 1 = 1
  hK : ∀ t, b⁻¹ * map F P G p (d t) * b ∈ K
  hdet : ∀ t, det (map F P G p (d t)) = det t

variable {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {det : AdelicGroupPoints F G →* Γ} (hK : IsIwasawaCompact p K) (L : CompactDeterminantLift p K det)

namespace CompactDeterminantLift

/-- A right multiplier at the point `b * k` implementing left translation
by the lift of `det t`. -/
def multiplier (k t : K) : K :=
  ⟨(L.b * k.val)⁻¹ * map F P G p (L.d t) * (L.b * k.val), by
    simpa only [mul_inv_rev, mul_assoc] using
      K.mul_mem (K.mul_mem (K.inv_mem k.property) (L.hK t)) k.property⟩

omit [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsClosedImmersion p.hom.hom.left] in
theorem continuous_multiplier (k : K) : Continuous (L.multiplier k) :=
  (continuous_const.mul (((map F P G p).continuous.comp L.hd))).mul continuous_const |>.subtype_mk _

section
omit [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsClosedImmersion p.hom.hom.left]
@[simp] theorem multiplier_one (k : K) : L.multiplier k 1 = 1 := by
  ext1
  simp [multiplier, L.h1]

theorem det_multiplier (k t : K) : det (L.multiplier k t).val = det t := by
  change det ((_ * _)⁻¹ * map F P G p (L.d t) * _) = _
  rw [map_mul, map_mul, map_inv, L.hdet, mul_right_comm, inv_mul_cancel, one_mul]

theorem mul_multiplier (k t : K) :
    L.b * k.val * (L.multiplier k t).val = map F P G p (L.d t) * (L.b * k.val) := by
  simp only [multiplier, ← mul_assoc, mul_inv_cancel, one_mul]
end

section
omit [LocallyOfFiniteType G.X.hom]
include hK in
theorem halfModulus_lift (t : K) : δ (L.d t) = 1 := by
  apply mul_right_cancel₀ (hK.heightPower_ne_zero (halfModulusParameter F P) (L.b * (1 : K).val))
  rw [one_mul, ← hK.heightPower_map_mul, ← L.mul_multiplier, hK.heightPower_mul_right _ _
    (L.multiplier _ t).property]

include hK in
/-- A common right level before removing determinant twists suffices for
local constancy of the whole family of untwisted values on `b K`. -/
theorem locallyConstant {I : Type*} (v : I → H → ℂ) (ξ : I → Γ →* ℂˣ)
    (hp : ∀ i q g, v i (map F P G p q * g) = δ q * v i g)
    (hr : ∀ᶠ t : K in 𝓝 1, ∀ i g, v i (g * t.val) = (ξ i (det t) : ℂ) * v i g) :
    IsLocallyConstant (fun k : K => fun i => v i (L.b * k.val)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  have ht : Tendsto (fun y : K => k⁻¹ * y) (𝓝 k) (𝓝 1) := by
    rw [← inv_mul_cancel k]
    exact (continuous_const.mul continuous_id : Continuous (fun y : K => k⁻¹ * y)).tendsto k
  have hc : Tendsto (L.multiplier k) (𝓝 1) (𝓝 1) := by
    simpa only [L.multiplier_one] using (L.continuous_multiplier k).tendsto 1
  filter_upwards [ht.eventually hr, (hc.comp ht).eventually hr] with y hy hy'
  funext i
  have h := hy' i (L.b * k.val)
  simp only [Function.comp_apply, L.mul_multiplier, hp, L.halfModulus_lift hK, one_mul,
    L.det_multiplier, ← hy i] at h
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left] using h.symm

include hK L in
/-- The sections in the preceding local constancy result span a finite-dimensional
space, regardless of the number of determinant characters. -/
theorem finiteDimensional {I : Type*} (v : I → H → ℂ) (ξ : I → Γ →* ℂˣ)
    (hp : ∀ i q g, v i (map F P G p q * g) = δ q * v i g)
    (hr : ∀ᶠ t : K in 𝓝 1, ∀ i g, v i (g * t.val) = (ξ i (det t) : ℂ) * v i g) :
    FiniteDimensional ℂ (Submodule.span ℂ (range v)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  apply finite_span_of_finite_rows v _ (L.locallyConstant hK v ξ hp hr).range_finite
  intro x
  obtain ⟨q,k,hk,rfl⟩ := hK.exists_eq x
  obtain ⟨r,l,hl,he⟩ := hK.exists_eq L.b
  refine ⟨(⟨l,hl⟩ : K)⁻¹ * ⟨k,hk⟩, δ (q * r⁻¹), fun i => ?_⟩
  rw [← hp, ← he]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel_left]

end

omit [LocallyOfFiniteType G.X.hom] in
/-- An adelic test invariant under the infinite factor of the maximal
compact is left invariant in a neighborhood of the identity in that compact. -/
theorem eventually_left_fixed (hk : IsMaximalCompactSubgroup F G K) {f : H → ℂ}
    (hf : IsAdelicTestFunction F G f)
    (hi : ∀ k, ofInfinite F G k ∈ K → ∀ g, f (ofInfinite F G k * g) = f g) :
    ∀ᶠ t : K in 𝓝 1, ∀ g, f (t.val⁻¹ * g) = f g := by
  obtain ⟨U,hU,hfU⟩ := hf.2.2
  have he : Continuous (fun t : K => finite F G t.val⁻¹) :=
    (finite F G).continuous.comp continuous_subtype_val.inv
  filter_upwards [(hU.preimage he).mem_nhds (show finite F G (1 : K).val⁻¹ ∈ U by
    simp only [Subgroup.coe_one, inv_one, map_one, U.one_mem])] with t ht g
  have hi' := ((hk.mem_iff _).mp (K.inv_mem t.property)).1
  have hp : ofInfinite F G (infinite F G t.val⁻¹) * ofFinite F G (finite F G t.val⁻¹) = t.val⁻¹ := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]
  rw [← hp, mul_assoc, hi _ hi', hfU _ ht]

include hK L in
/-- The untwisted induced convolutions span a finite-dimensional space as the
input and inducing parameter vary. The same test is used throughout. -/
theorem convolution_span {I : Type*} (φ : I → H → ℂ) (ξ : I → Γ →* ℂˣ)
    (hφ : ∀ i q g, φ i (map F P G p q * g) =
      δ q * (ξ i (det (map F P G p q)) : ℂ) * φ i g)
    {f : H → ℂ} (hf : ∀ᶠ t : K in 𝓝 1, ∀ g, f (t.val⁻¹ * g) = f g) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (fun z : I × ComplexCharacterParameter F P =>
      characterMultiple ((ξ z.1).comp det)⁻¹ (hK.inducedConvolution z.2 f (φ z.1))))) := by
  apply L.finiteDimensional hK _ (fun z => (ξ z.1)⁻¹)
  · rintro ⟨i,lam⟩ q g
    have h : hK.inducedConvolution lam f (φ i) (map F P G p q * g) =
        δ q * (ξ i (det (map F P G p q)) : ℂ) * hK.inducedConvolution lam f (φ i) g := by
      unfold IsIwasawaCompact.inducedConvolution
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [IsIwasawaCompact.inducedRightTranslate, IsIwasawaCompact.parameterTwist,
        mul_assoc (map F P G p _), hK.heightPower_map_mul, hφ, parameterPower_neg]
      have hn := parameterPower_ne_zero lam q
      field_simp
    simp only [characterMultiple, h, MonoidHom.inv_apply, MonoidHom.comp_apply, map_mul,
      Units.val_inv_eq_inv_val, Units.val_mul]
    have hn := (ξ i (det (map F P G p q))).ne_zero
    have hn' := (ξ i (det g)).ne_zero
    field_simp
  · filter_upwards [hf] with t ht z g
    rw [characterMultiple, characterMultiple, hK.inducedConvolution_mul_right_of_mem _ _ _ t.property,
      show (fun g => f (t.val⁻¹ * g)) = f from funext ht]
    simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, map_mul, Units.val_mul, mul_assoc]
    exact mul_left_comm _ _ _

end CompactDeterminantLift
end Langlands.KazhdanPatterson.RankTwoMoments
