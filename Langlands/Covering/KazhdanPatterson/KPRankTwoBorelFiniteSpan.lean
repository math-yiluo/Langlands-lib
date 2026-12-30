import Langlands.Covering.KazhdanPatterson.KPRankTwoCompactSections
import Langlands.Global.AdelicNormalizedConvolutionCompact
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
variable {F : Type} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {Γ : Type*} [CommGroup Γ]
local notation "H" => AdelicGroupPoints F G
local notation "Q" => AdelicGroupPoints F P
local notation "δ" => parameterPower F P (halfModulusParameter F P)
variable {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {det : AdelicGroupPoints F G →* Γ} (hK : IsIwasawaCompact p K) (L : CompactDeterminantLift p K det)

namespace CompactDeterminantLift

local notation "K∞" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "Hf" => FiniteAdelicGroupPoints F G

omit [LocallyOfFiniteType P.X.hom] in
/-- One space controls all restrictions to a fixed translate of the full compact,
uniformly in the continuous input and the parameter. -/
theorem compactRestrictions (hk : IsMaximalCompactSubgroup F G K)
    {f : H → ℂ} (hf : IsLeftFiniteTestFunction F G K∞ f) (b : H) :
    ∃ E : Submodule ℂ (K → ℂ), FiniteDimensional ℂ E ∧
      ∀ v : H → ℂ, Continuous v → ∀ lam,
        (fun k : K => hK.inducedConvolution lam f v (b * k.val)) ∈ E := by
  obtain ⟨E,hE,he⟩ := hK.exists_finiteDimensional_inducedConvolution_compactRestrictions hf
  obtain ⟨U,ho,hu⟩ := hK.integral_translate_has_finite_level hk hf
  let r : K → Hf ⧸ U := fun k => QuotientGroup.mk (finite F G k.val)
  have hr : IsLocallyConstant r := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro k
    have hc : Continuous (fun y : K => (finite F G k.val)⁻¹ * finite F G y.val) :=
      continuous_const.mul ((finite F G).continuous.comp continuous_subtype_val)
    filter_upwards [(ho.preimage hc).mem_nhds (show (finite F G k.val)⁻¹ * finite F G k.val ∈ U by
      rw [inv_mul_cancel]
      exact U.one_mem)] with y hy
    exact (QuotientGroup.eq.mpr hy).symm
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let := hr.range_finite.fintype
  let ki : K → K∞ := fun k => ⟨infinite F G k.val, ((hk.mem_iff _).mp k.property).1⟩
  let T : (range r → E) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun w k => (w ⟨r k,mem_range_self k⟩).val (ki k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.range T, inferInstance, fun v hv lam => ?_⟩
  refine ⟨fun a => ⟨_,he v hv lam (b * ofFinite F G a.val.out)⟩,funext fun k => ?_⟩
  change hK.inducedConvolution lam f v
    (b * ofFinite F G (r k).out * ofInfinite F G (infinite F G k.val)) = _
  obtain ⟨l,hl⟩ := QuotientGroup.mk_out_eq_mul (s := U) (finite F G k.val)
  have hprod : b * ofFinite F G (r k).out * ofInfinite F G (infinite F G k.val) =
      b * k.val * ofFinite F G l.val := by
    change (r k).out = _ at hl
    rw [hl, mul_assoc, ← (factors_commute F G _ _).eq, map_mul, ← mul_assoc (ofInfinite F G _),
      ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections, mul_assoc]
  rw [hprod, hu _ l.property]

omit [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsClosedImmersion p.hom.hom.left] in
include hK in
/-- Every parabolic orbit has a representative in the translate by `L.b` whose
compact coordinate has determinant one. -/
theorem exists_det_one (x : H) :
    ∃ (q : Q) (u : K), det u.val = 1 ∧ map F P G p q * (L.b * u.val) = x := by
  obtain ⟨q,k,hk,rfl⟩ := hK.exists_eq x
  obtain ⟨a,l,hl,ha⟩ := hK.exists_eq L.b
  let t : K := (⟨l,hl⟩ : K)⁻¹ * ⟨k,hk⟩
  have ht : map F P G p (q * a⁻¹) * (L.b * t.val) = map F P G p q * k := by
    rw [← ha]
    simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel_left]
  refine ⟨q * a⁻¹ * L.d t, (L.multiplier 1 t)⁻¹ * t, ?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, L.det_multiplier, inv_mul_cancel]
  have hm := L.mul_multiplier 1 t
  simp only [Subgroup.coe_one, mul_one] at hm
  rw [map_mul, mul_assoc, ← mul_assoc (map F P G p (L.d t)), ← hm, Subgroup.coe_mul,
    Subgroup.coe_inv, mul_assoc L.b, mul_inv_cancel_left, ht]

include L in
/-- Removing the determinant character leaves a finite-dimensional family even
for tests with a finite-dimensional space of archimedean left translates. -/
theorem convolution_span_leftFinite (hk : IsMaximalCompactSubgroup F G K)
    {I : Type*} (φ : I → H → ℂ) (ξ : I → Γ →* ℂˣ) (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i q g, φ i (map F P G p q * g) =
      δ q * (ξ i (det (map F P G p q)) : ℂ) * φ i g)
    {f : H → ℂ} (hf : IsLeftFiniteTestFunction F G K∞ f) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (fun z : I × ComplexCharacterParameter F P =>
      characterMultiple ((ξ z.1).comp det)⁻¹ (hK.inducedConvolution z.2 f (φ z.1))))) := by
  obtain ⟨E,hE,he⟩ := compactRestrictions hK hk hf L.b
  choose q u hdet hx using L.exists_det_one hK
  let T : E →ₗ[ℂ] (H → ℂ) :=
    LinearMap.pi fun x => δ (q x) • ((LinearMap.proj (u x)).comp E.subtype)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,lam⟩,rfl⟩
  refine ⟨⟨_, E.smul_mem (ξ i (det L.b) : ℂ)⁻¹ (he _ (hc i) lam)⟩, funext fun x => ?_⟩
  change δ (q x) * ((ξ i (det L.b) : ℂ)⁻¹ * hK.inducedConvolution lam f (φ i) (L.b * (u x).val)) =
    characterMultiple ((ξ i).comp det)⁻¹ (hK.inducedConvolution lam f (φ i)) x
  conv_rhs => rw [← hx x]
  rw [characterMultiple, hK.integral_translate_left_equivariant f (φ i) lam (q x) _ (hφ i (q x))]
  simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, map_mul, hdet,
    Units.val_inv_eq_inv_val, Units.val_mul]
  have hn := (ξ i (det (map F P G p (q x)))).ne_zero
  have hn' := (ξ i (det L.b)).ne_zero
  field_simp
  simp

end CompactDeterminantLift
end Langlands.KazhdanPatterson.RankTwoMoments
