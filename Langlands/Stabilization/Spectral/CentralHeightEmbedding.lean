import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.Global.CharacterRestrictionRealDual

/-! # The ambient split centre inside Levi heights and the central determinant -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Spectral.LeviHeight

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula.TwistedDiscrete
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Linear

variable {U V : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- In the determinant modulo the twisted centre, the contribution of the
ambient heights is the central determinant used in the Fourier normalization. -/
theorem abs_quotientDet_of_embedding (i : U →ₗ[ℝ] V) (hi : Function.Injective i)
    (T : U →ₗ[ℝ] U) (B : V →ₗ[ℝ] V) (hB : ∀ x, B (i x) = i (T x))
    (W Z : Submodule ℝ V) (hW : LinearMap.range i = W)
    (hZ : Z = W ⊓ LinearMap.ker (B - 1))
    (hw : W ≤ W.comap (B - 1)) (hz : Z ≤ Z.comap (B - 1)) :
    |quotientDet Z (B - 1) hz| = centralDeterminant T * |quotientDet W (B - 1) hw| := by
  have hZW : Z ≤ W := hZ.le.trans inf_le_left
  let S := W.map Z.mkQ
  let f : U →ₗ[ℝ] S := (Z.mkQ.comp i).codRestrict S fun x =>
    ⟨i x, hW ▸ LinearMap.mem_range_self i x, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨q, v, hv, rfl⟩
    rw [← hW] at hv
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, rfl⟩
  let K := LinearMap.ker (1 - T)
  have hk : K = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    change (1 - T) x = 0 ↔ Submodule.Quotient.mk (i x) = (0 : V ⧸ Z)
    rw [Submodule.Quotient.mk_eq_zero, hZ, Submodule.mem_inf,
      and_iff_right (show i x ∈ W from hW ▸ LinearMap.mem_range_self i x),
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply,
      Module.End.one_apply, Module.End.one_apply, hB, sub_eq_zero, sub_eq_zero,
      hi.eq_iff, eq_comm]
  let E : (U ⧸ K) ≃ₗ[ℝ] S := LinearEquiv.ofBijective (K.liftQ f hk.le)
    ⟨LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot f hk.le hk.ge),
     LinearMap.range_eq_top.mp (by rw [Submodule.range_liftQ, LinearMap.range_eq_top.mpr hf])⟩
  let C : S →ₗ[ℝ] S := (Z.mapQ Z (B - 1) hz).restrict
    (fun _ hx => map_mkQ_le_comap Z W (B - 1) hz hw hx)
  have hC : C = E.toLinearMap ∘ₗ ((-1 : ℝ) • centralQuotientMap T) ∘ₗ E.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨q, rfl⟩ := E.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [LinearMap.smul_apply, neg_one_smul, centralQuotientMap_mk, map_neg]
    apply Subtype.ext
    change Z.mkQ ((B - 1) (i x)) = -Z.mkQ (i ((1 - T) x))
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
      hB, map_sub i, ← map_neg, neg_sub]
  rw [quotientDet_mul Z W hZW (B - 1) hz hw, abs_mul]
  change |LinearMap.det C| * _ = _
  rw [hC, LinearMap.det_conj, LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, centralDeterminant]

end Linear

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (X : InducingParabolic D M)

set_option quotPrecheck false in
local notation "T₀" => (canonicalTorus F G).toGrp
local notation "i₀" => canonicalComponent F G
local notation "jA" => AdelicGroupPoints.map F M G (X.l ≫ X.p)
local notation "H" => AdelicGroupPoints F G

/-- Embed the ambient height space in the Levi coordinates by lifting the
split component of `G` into the parabolic through its Levi. -/
def centralEmbedding : RealCharacterDual F G →ₗ[ℝ] (Fin X.n → ℝ) :=
  haveI := canonical_finiteIndex F G D.hG
  let h := canonical_characterRestrict_injective F G centralSplitTorusCharacter D.hG
  let e := realCharacterDualRestrictionEquiv F G T₀ i₀ h
  (coordinates X).comp ((realCharacterDualMap F T₀ X.P (splitCentreParabolicLift X.r)).comp
    e.symm.toLinearEquiv.toLinearMap)

/-- The embedding sends the ambient logarithm of a split central point
to the height of any Levi point representing it. -/
theorem centralEmbedding_log (m : AdelicGroupPoints F M)
    (hm : (jA) m ∈ canonicalSubgroup F G) :
    centralEmbedding X (characterLog F G ((jA) m)) = height X m := by
  have := canonical_finiteIndex F G D.hG
  let h := canonical_characterRestrict_injective F G centralSplitTorusCharacter D.hG
  let e := realCharacterDualRestrictionEquiv F G T₀ i₀ h
  let : Mono X.p.hom.hom := Over.mono_of_mono_left _
  rw [canonicalSubgroup_eq_imageSubgroup] at hm
  obtain ⟨t, _, ht⟩ := hm
  change map F T₀ G i₀ t = (jA) m at ht
  have ht' : map F T₀ X.P (splitCentreParabolicLift X.r) t = map F M X.P X.l m := by
    rw [← splitCentreParabolicLift_comp X.r, map_comp_apply_of_hom,
      map_comp_apply_of_hom] at ht
    exact (cancel_mono X.p.hom.hom).mp ht
  rw [← ht, height, ← ht', characterLog_map, characterLog_map]
  change coordinates X (realCharacterDualMap F T₀ X.P (splitCentreParabolicLift X.r)
    (e.symm (e (characterLog F T₀ t)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

private theorem exists_central_preimage {z : H} (hz : z ∈ canonicalSubgroup F G) :
    ∃ m, (jA) m = z := by
  rw [canonicalSubgroup_eq_imageSubgroup] at hz
  obtain ⟨t, _, ht⟩ := hz
  change map F T₀ G i₀ t = z at ht
  have hk : (splitCentreParabolicLift X.r ≫ X.π) ≫ X.l = splitCentreParabolicLift X.r := by
    unfold splitCentreParabolicLift
    simp only [Category.assoc, reassoc_of% X.hπ]
  refine ⟨map F T₀ M (splitCentreParabolicLift X.r ≫ X.π) t, ?_⟩
  rw [← map_comp_apply_of_hom, ← Category.assoc, hk, splitCentreParabolicLift_comp, ht]

omit [IsAffineHom G.X.hom] in
private theorem log_surjective (hG : IsConnectedReductive G) (v : RealCharacterDual F G) :
    ∃ z ∈ canonicalSubgroup F G, characterLog F G z = v := by
  obtain ⟨z, hz⟩ := (positiveCentreLogEquiv F G hG).surjective (Multiplicative.ofAdd v)
  rw [positiveCentreLogEquiv_apply] at hz
  exact ⟨z.val, z.property, hz⟩

theorem centralEmbedding_injective : Function.Injective (centralEmbedding X) := by
  intro u v huv
  obtain ⟨z, hz, rfl⟩ := log_surjective D.hG u
  obtain ⟨w, hw, rfl⟩ := log_surjective D.hG v
  obtain ⟨m, rfl⟩ := exists_central_preimage X hz
  obtain ⟨n, rfl⟩ := exists_central_preimage X hw
  rw [centralEmbedding_log X m hz, centralEmbedding_log X n hw] at huv
  have he := InducedInnerProductSesquilinear.coordinateMap_injective X.e huv
  rw [map_comp_apply_of_hom, map_comp_apply_of_hom, characterLog_map, he, ← characterLog_map]

theorem range_centralEmbedding : LinearMap.range (centralEmbedding X) = centralHeights X := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz, rfl⟩ := log_surjective D.hG v
    obtain ⟨m, rfl⟩ := exists_central_preimage X hz
    rw [centralEmbedding_log X m hz]
    exact Submodule.subset_span ⟨m, hz, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, centralEmbedding_log X m hm⟩

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] (B : Datum D.hG A) (hθ : IsGeometricTwist B.θ)
  (d : twistedNormalizer (rationalSubgroup F G) (leviDatum X B.θ).MF B.θ)

include hθ in
/-- On the ambient heights the action of the twisted normalizer is `θa`,
independently of its rational component. -/
theorem action_centralEmbedding (x : RealCharacterDual F G) :
    action X B.θ d.val (centralEmbedding X x) = centralEmbedding X (B.θa x) := by
  have ha := action_spec X (((leviHeightAction X B.θ hθ).2 d.val d.property).1)
  obtain ⟨z, hz, rfl⟩ := log_surjective D.hG x
  have ht : B.θ z ∈ canonicalSubgroup F G := by
    obtain ⟨t, ht⟩ := hθ.1
    rw [ht]
    exact map_mem_canonicalSubgroup t hz
  obtain ⟨m, rfl⟩ := exists_central_preimage X hz
  obtain ⟨n, hn⟩ := exists_central_preimage X ht
  rw [centralEmbedding_log X m hz, ← B.log_θ, ← hn, centralEmbedding_log X n (hn ▸ ht)]
  apply ha.2
  have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G ht) d.val
  rw [hn, adjoint_apply, hc, mul_inv_cancel_right]

include hθ in
theorem twisted_le_comap :
    twistedCentralHeights X B.θ ≤
      (twistedCentralHeights X B.θ).comap (action X B.θ d.val - 1) := by
  intro x hx
  have hfix := ((leviHeightAction X B.θ hθ).2 d.val d.property).2.2.1
  rw [Submodule.mem_comap, LinearMap.mem_ker.mp (show x ∈ LinearMap.ker
    (action X B.θ d.val - 1) from (hfix.le hx).2)]
  exact Submodule.zero_mem _

/-- The determinant on the full quotient by the twisted centre. -/
def fullDet (hθ : IsGeometricTwist B.θ)
    (d : twistedNormalizer (rationalSubgroup F G) (leviDatum X B.θ).MF B.θ) : ℝ :=
  quotientDet (twistedCentralHeights X B.θ) (action X B.θ d.val - 1)
    (twisted_le_comap X B hθ d)

/-- The determinant modulo the fixed split centre splits into the central
Jacobian and the determinant modulo all ambient split heights. -/
theorem abs_fullDet :
    |fullDet X B hθ d| = centralDeterminant B.θa * |(leviDatum X B.θ).det d.val| :=
  abs_quotientDet_of_embedding (centralEmbedding X) (centralEmbedding_injective X)
    B.θa (action X B.θ d.val) (action_centralEmbedding X B hθ d) _ _
    (range_centralEmbedding X) (((leviHeightAction X B.θ hθ).2 d.val d.property).2.2.1)
    (le_comap_action_sub_one X B.θ d.val) (twisted_le_comap X B hθ d)

/-- The extra determinant in the normalization never removes a regular class. -/
theorem fullDet_ne_zero_iff :
    fullDet X B hθ d ≠ 0 ↔ IsMWRegular X B.θ d.val := by
  have : FiniteDimensional ℝ (RealCharacterDual F G) :=
    FiniteDimensional.of_injective _ (centralEmbedding_injective X)
  obtain ⟨n, hn, ht⟩ := B.periodic
  rw [((leviHeightAction X B.θ hθ).2 d.val d.property).2.2.2, ← abs_ne_zero,
    abs_fullDet, mul_ne_zero_iff, and_iff_right (centralDeterminant_pos hn ht).ne', abs_ne_zero]

/-- The class coefficient times the normalized test contains exactly one
inverse central determinant, absorbed here into the full determinant. -/
theorem coefficient_mul_test (f : H → ℂ) (p : A) (g : H) :
    ((leviDatum X B.θ).coefficient ⟦d⟧ : ℂ) * B.test f p g =
      (weylOrder (rationalSubgroup F G) (leviDatum X B.θ).MF : ℂ)⁻¹ *
        (↑|fullDet X B hθ d| : ℂ)⁻¹ * (𝐞 (-⟪B.height g, p⟫) : ℂ) * f g := by
  rw [LeviDatum.coefficient, LeviDatum.classDet_mk, Datum.test_apply, abs_fullDet]
  push_cast
  rw [mul_inv]
  ring

end Langlands.Stabilization.Spectral.LeviHeight
