import Langlands.Stabilization.Ordinary.RealizedDomains
import Langlands.Stabilization.Geometric.ProjectedHeight
import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Representation.RealReductive.BiKFiniteTrace

/-! # Central projection extended off the height domain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Classical CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedLevels

variable {F : Type} [Field F] [NumberField F]

section Outside
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom
variable {G : GlobalKGroup F} {B : PlaceTests F} {C : DiscreteInduction.Coordinates B G}
  {i : G.Index} {A : CentralDatum F (G.component i).G}
set_option quotPrecheck false in
local notation "H" => (G.component i).G

/-- Beyond the original set of places the outside compact is obtained by
intersecting the original compact with the smaller away subgroup. -/
theorem OutsideFits.restrict_iff {L M : A.Level} (hL : OutsideFits C i L)
    (hM : OutsideFits C i M) (x : awaySubgroup F H M.V) (hx : x.val ∈ awaySubgroup F H L.V)
    (h : L.V ⊆ M.V) : x ∈ M.K ↔ (⟨x.val, hx⟩ : awaySubgroup F H L.V) ∈ L.K := by
  rw [hM x, hL ⟨x.val, hx⟩]
  constructor
  · intro he p hp
    by_cases hm : Sum.inr p ∈ M.V
    · have h1 : (C.loc (Sum.inr p) i).atPlace x.val = 1 := by
        apply toPlacePoints_injective (C.loc _ i)
        rw [toPlacePoints_atPlace, map_one, (mem_awaySubgroup F H M.V).mp x.property _ hm]
      change (C.loc _ i).atPlace x.val ∈ _
      rw [h1]
      exact Subgroup.one_mem _
    exact he p hm
  · exact fun he p hp => he p (fun ht => hp (h ht))

/-- Compactness gives a single threshold for support and invariance under
all compatible outside subgroups. -/
theorem eventually_fits {L : A.Level} (hL : OutsideFits C i L) (f : A.D.normOne) :
    ∃ S : Finset (Place F), ∀ M : A.Level, S ⊆ M.V → (∀ w, Sum.inl w ∈ M.V) →
      OutsideFits C i M → FitsLevel M f := by
  obtain ⟨g, rfl⟩ := A.D.toNormOne_surjective f
  obtain ⟨b, _, _, _, hr⟩ := g.property.2.2.2
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp L.isOpen
  have h1 : (1 : AdelicGroupPoints F H) ∈ O := by
    change (1 : awaySubgroup F H L.V) ∈ Subtype.val ⁻¹' O
    rw [he]
    exact L.K.one_mem
  have hc := (A.D.isTest g).2.1
  have hc' := L.compact.image (continuous_subtype_val (p := fun x => x ∈ awaySubgroup F H L.V))
  have h1' : (1 : AdelicGroupPoints F H) ∈ finite F H ⁻¹' (b.level : Set _) := by
    change finite F H 1 ∈ b.level
    rw [map_one]
    exact b.level.one_mem
  obtain ⟨S, hs⟩ := eventually_atTop.1 ((eventually_awayPart_mem hc.isCompact ho h1).and
    (eventually_away_mem hc' (b.level.isOpen.preimage (finite F H).continuous) h1'))
  refine ⟨L.V ∪ S, fun M hm ha hM => ?_⟩
  have h : L.V ⊆ M.V := Finset.subset_union_left.trans hm
  have hsub (k : awaySubgroup F H M.V) : k.val ∈ awaySubgroup F H L.V :=
    (mem_awaySubgroup F H L.V).mpr fun v hv =>
      (mem_awaySubgroup F H M.V).mp k.property v (h hv)
  obtain ⟨hu, hv⟩ := hs M.V (Finset.subset_union_right.trans hm)
  constructor
  · intro x hx
    rw [hL.restrict_iff hM _ (hsub _) h]
    apply SetLike.mem_coe.mp
    rw [← he]
    exact hu x.val (subset_tsupport _ hx)
  · intro k hk x
    have hk' := (hL.restrict_iff hM k (hsub k) h).mp hk
    have ht := hr (finite F H k.val) (hv k.val ⟨_, hk', rfl⟩ k.property) x.val
    change g.val (x.val * ofFinite F H (finite F H k.val)) = g.val x.val at ht
    rw [ofFinite_away ha k] at ht
    exact ht

end Outside

open PositiveRealTorus

namespace Coverage

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
local notation "B" => AdelicGroupPoints F H
local notation "N" => normOneSubgroup F H
local notation "Bf" => FiniteAdelicGroupPoints F H
local notation "M" => InfiniteAdelicGroupPoints F H

/-- A central height correction with no finite coordinates. On the height
domain it produces the shift needed to evaluate the projection. -/
structure Correction (A : CentralDatum F H) where
  part : B →ₜ* A.Z
  unmodified : ∀ x ∈ N, part x = 1
  arch : ∀ x, finite F H (part x).val = 1
  correct : ∀ x ∈ domain A.Z, (part x).val⁻¹ * x ∈ N

theorem correction_of_image (A : CentralDatum F H) (hH : IsConnectedReductive H)
    {J : GroupScheme (Spec (CommRingCat.of F))} (hJ : IsConnectedReductive J) (i : J ⟶ H)
    (hZ : A.Z = (AdelicGroupPoints.map F J H i).toMonoidHom.range) :
    Nonempty (Correction A) := by
  have := hJ.isAffineHom
  let : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  obtain ⟨T, j, hj⟩ := (splitComponentStatement F J hJ).1
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hJ hj
  let := characterRestrictionFiniteIndexStatement F J hJ T j hj
  obtain ⟨I, hI, ⟨e⟩⟩ := hj.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let := finiteDimensional_height hH
  let L := realCharacterDualMap F J H i
  obtain ⟨u, hu⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨r, hr⟩ := u.exists_extend
  have hright (y : RealCharacterDual F H) (hy : y ∈ L.range) : L (r y) = y := by
    have he : r y = u ⟨y, hy⟩ := DFunLike.congr_fun hr ⟨y, hy⟩
    rw [he]
    exact congrArg Subtype.val (DFunLike.congr_fun hu ⟨y, hy⟩)
  let v : B →ₜ* Multiplicative (RealCharacterDual F J) :=
    { toFun := fun x => Multiplicative.ofAdd (r (characterLog F H x))
      map_one' := show r ((characterLogHom F H 1).toAdd) = 0 by rw [map_one]; exact map_zero r
      map_mul' := fun x y => by
        change r ((characterLogHom F H (x * y)).toAdd) = _
        rw [map_mul]; exact map_add r _ _
      continuous_toFun := r.continuous_of_finiteDimensional.comp (continuous_characterLog F H) }
  let w := (logSection F J T j hinj I e).comp v
  let c := (AdelicGroupPoints.map F J H i).comp w
  let d : B →ₜ* A.Z :=
    { toFun := fun x => ⟨c x, by rw [hZ]; exact ⟨w x, rfl⟩⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun x y => Subtype.ext (map_mul c x y)
      continuous_toFun := c.continuous.subtype_mk (fun x => by rw [hZ]; exact ⟨w x, rfl⟩) }
  refine ⟨⟨d, ?_, ?_, ?_⟩⟩
  · intro x hx
    have he : v x = 1 := by
      change r (characterLog F H x) = 0
      rw [(characterLog_eq_zero_iff F H x).mpr hx, map_zero]
    apply Subtype.ext
    change AdelicGroupPoints.map F J H i (logSection F J T j hinj I e (v x)) = 1
    rw [he, map_one, map_one]
  · intro x
    change finite F H (AdelicGroupPoints.map F J H i (logSection F J T j hinj I e (v x))) = 1
    rw [finite_map, logSection_apply, RepresentationGrowth.finite_positivePointMap F T j hj.1.1.1,
      map_one]
  · intro x hx
    rw [hZ, mem_domain_map hJ i] at hx
    have he : characterLogHom F H (d x).val = characterLogHom F H x := by
      change characterLog F H (AdelicGroupPoints.map F J H i (w x)) = characterLog F H x
      rw [characterLog_map]
      have hw : characterLog F J (w x) = r (characterLog F H x) :=
        characterLogHom_logSection F J T j hinj I e (v x)
      rw [hw]
      exact hright _ hx
    apply (characterLog_eq_zero_iff F H _).mp
    change characterLogHom F H ((d x).val⁻¹ * x) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]

variable {A : CentralDatum F H}
attribute [local instance] CentralDatum.invariant CentralDatum.finite

/-- Average against the kernel of the central height map, without restricting
the argument to norm one. -/
def average (A : CentralDatum F H) (g : B → ℂ) (x : B) : ℂ :=
  ∫ u : kernel A.Z, g (u.val.val * x) * (A.ζ (inclusion A.Z u) : ℂ) ∂A.dz

theorem average_mul (g : B → ℂ) (z : kernel A.Z) (x : B) :
    average A g (z.val.val * x) = (A.ζ (inclusion A.Z z) : ℂ)⁻¹ * average A g x := by
  unfold average
  rw [← integral_mul_right_eq_self («μ» := A.dz)
    (fun u : kernel A.Z => g (u.val.val * x) * (A.ζ (inclusion A.Z u) : ℂ)) z,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul]
  field_simp

namespace Correction
variable (d : Correction A)

/-- The extension uses the same ambient test on every fibre. -/
def full (g : B → ℂ) (x : B) : ℂ :=
  (A.ζ (d.part x) : ℂ)⁻¹ * average A g ((d.part x).val⁻¹ * x)

theorem full_eq (g : A.D.ordinary.space) (x : domain A.Z) :
    d.full g.val x.val = A.project (A.D.toNormOne g) x := by
  rw [A.project_apply, project_eq A.Z A.dz A.ζ _ x (d.part x.val)⁻¹ (d.correct _ x.property),
    map_inv, Circle.coe_inv]
  rfl

theorem full_central (g : B → ℂ) (z : A.Z) (x : B) :
    d.full g (z.val * x) = (A.ζ z : ℂ)⁻¹ * d.full g x := by
  let t := (d.part z.val)⁻¹ * z
  let u : kernel A.Z := ⟨⟨t.val, d.correct _ (center_le_domain A.Z z.property)⟩, t.property⟩
  have he : (d.part (z.val * x)).val⁻¹ * (z.val * x) = u.val.val * ((d.part x).val⁻¹ * x) := by
    rw [map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc, ← mul_assoc (d.part z.val).val⁻¹]
    change (d.part x).val⁻¹ * (t.val * x) = t.val * ((d.part x).val⁻¹ * x)
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (A.central t.property), mul_assoc]
  have hc : inclusion A.Z u = (d.part z.val)⁻¹ * z := rfl
  unfold full
  rw [he, average_mul, hc]
  simp only [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
  field_simp

theorem full_support (g : B → ℂ) (x : B) (hx : d.full g x ≠ 0) :
    ∃ z : A.Z, g (z.val * x) ≠ 0 := by
  by_contra! he
  apply hx
  unfold full average
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_))
  dsimp only [Pi.zero_apply]
  rw [← mul_assoc, show g (u.val.val * (d.part x).val⁻¹ * x) = 0 from
    he (inclusion A.Z u * (d.part x)⁻¹), zero_mul]

theorem full_translate (g : B → ℂ) {a b : B} (ha : a ∈ N) (hb : b ∈ N) (x : B) :
    d.full g (a * x * b) = d.full (fun y => g (a * y * b)) x := by
  unfold full average
  rw [map_mul d.part, map_mul d.part, d.unmodified a ha, d.unmodified b hb, one_mul, mul_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h1 := Subgroup.mem_center_iff.mp (A.central (A.Z.inv_mem (d.part x).property)) a
  have h2 := Subgroup.mem_center_iff.mp (A.central (inclusion A.Z u).property) a
  change a * u.val.val = u.val.val * a at h2
  simp only [mul_assoc]
  rw [← mul_assoc (d.part x).val⁻¹ a, ← h1, mul_assoc a, ← mul_assoc u.val.val a, ← h2,
    mul_assoc a]

theorem full_right (g : A.D.ordinary.space) :
    ∃ U : OpenSubgroup Bf, IsCompact (U : Set Bf) ∧
      ∀ k ∈ U, ∀ x : B, d.full g.val (x * ofFinite F H k) = d.full g.val x := by
  obtain ⟨b, _, _, _, hr⟩ := g.property.2.2.2
  have hc : IsCompact (b.level : Set Bf) :=
    A.D.compact_finite.of_isClosed_subset b.level.isClosed b.le
  refine ⟨b.level, hc, fun k hk x => ?_⟩
  have hmem : ofFinite F H k ∈ N := compactSubgroup_le_normOneSubgroup F H
    (b.level.toSubgroup.map (ofFinite F H).toMonoidHom) (hc.image (ofFinite F H).continuous)
    ⟨_, hk, rfl⟩
  have he : (fun y => g.val (1 * y * ofFinite F H k)) = g.val := by
    funext y
    rw [one_mul]
    exact hr k hk y
  simpa only [one_mul] using (d.full_translate g.val ((normOneSubgroup F H).one_mem) hmem x).trans
    (congrArg (fun f => d.full f x) he)

/-- An algebraic extension lets us apply the projection to the whole finite
span of translates. Its values outside the compactly supported continuous
functions play no role. -/
private theorem linear_extension :
    ∃ R : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ g : B → ℂ, Continuous g → HasCompactSupport g →
      R g = d.full g := by
  let E : C_c(B, ℂ) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s, hs⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (fun _ _ h => DFunLike.coe_injective h))
  have hint (f : C_c(B, ℂ)) (x : B) : Integrable (fun u : kernel A.Z =>
      f (u.val.val * x) * (A.ζ (inclusion A.Z u) : ℂ)) A.dz := by
    have hc : IsClosed (kernel A.Z : Set N) := A.closed.preimage continuous_subtype_val
    have hu : Continuous (fun u : kernel A.Z => u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ht : HasCompactSupport (fun u : kernel A.Z => f (u.val.val * x)) :=
      ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight x)).comp_isClosedEmbedding
        (isClosed_normOneSubgroup F H).isClosedEmbedding_subtypeVal).comp_isClosedEmbedding
          hc.isClosedEmbedding_subtypeVal
    exact ((f.continuous.comp (hu.mul continuous_const)).mul
      (continuous_subtype_val.comp (A.continuous.comp (hu.subtype_mk _)))).integrable_of_hasCompactSupport
        ht.mul_right
  let R : C_c(B, ℂ) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun f => d.full f
      map_add' := by
        intro f g
        funext x
        simp only [full, average, CompactlySupportedContinuousMap.add_apply, add_mul,
          Pi.add_apply, integral_add (hint f _) (hint g _), mul_add]
      map_smul' := by
        intro a f
        funext x
        simp only [full, average, CompactlySupportedContinuousMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]
        ring }
  refine ⟨R.comp s, fun g hc ht => ?_⟩
  let f : C_c(B, ℂ) := ⟨⟨g, hc⟩, ht⟩
  have he : s g = f := DFunLike.congr_fun hs f
  rw [LinearMap.comp_apply, he]
  rfl

private theorem finite_rows {X K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]
    (f : K → K → X → ℂ) (hl : ∀ b x, (fun a => f a b x) ∈ W)
    (hr : ∀ a x, (fun b => f a b x) ∈ W) :
    ∃ U : Submodule ℂ (X → ℂ), FiniteDimensional ℂ U ∧ ∀ a b, f a b ∈ U := by
  let ev (a : K) : Module.Dual ℂ W := (LinearMap.proj a).comp W.subtype
  let g (x : X) (b : K) : W := ⟨_, hl b x⟩
  let L (x : X) : Module.Dual ℂ W →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun φ b => φ (g x b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm (x : X) : ⊤ ≤ W.comap (L x) := by
    rw [← Langlands.RealReductive.span_range_eval_eq_top W]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hr a x
  let T (x : X) : Module.Dual ℂ W →ₗ[ℂ] W := (L x).codRestrict W (fun φ => hm x trivial)
  let P : Module.Dual ℂ (Module.Dual ℂ W →ₗ[ℂ] W) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun ψ x => ψ (T x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨P.range, inferInstance, fun a b => ?_⟩
  exact ⟨{ toFun := fun t => ev b (t (ev a))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }, rfl⟩

/-- The two bounds on compact coefficients give a common finite-dimensional
space for the simultaneous translates of the extended projection. -/
theorem full_finite (g : A.D.ordinary.space) :
    ∃ W : Submodule ℂ (B → ℂ), FiniteDimensional ℂ W ∧ ∀ a b : A.D.K,
      (fun x => d.full g.val (ofInfinite F H a.val * x * ofInfinite F H b.val)) ∈ W := by
  obtain ⟨c, hl, hr, _, _⟩ := g.property.2.2.2
  let := c.finite
  let j := ofInfinite F H
  let f (a b : A.D.K) (x : B) := g.val ((j a.val)⁻¹ * x * j b.val)
  have hl' (b : A.D.K) (x : B) : (fun a => f a b x) ∈ c.coeff := by
    simp only [f, mul_assoc]
    exact hl (x * j b.val)
  obtain ⟨U, hU, hu⟩ := finite_rows c.coeff f hl' (fun a x => hr ((j a.val)⁻¹ * x))
  have hn (a : A.D.K) : j a.val ∈ N := compactSubgroup_le_normOneSubgroup F H
    (A.D.K.map j.toMonoidHom) (A.D.compact.image j.continuous) ⟨_, a.property, rfl⟩
  obtain ⟨R, hR⟩ := d.linear_extension
  refine ⟨U.map R, inferInstance, fun a b => ⟨f a⁻¹ b, hu _ _, ?_⟩⟩
  have he : f a⁻¹ b = fun x => g.val (j a.val * x * j b.val) := by
    funext x
    simp only [f, Subgroup.coe_inv, map_inv, inv_inv]
  rw [he, hR]
  · exact funext fun x => (d.full_translate g.val (hn a) (hn b) x).symm
  · exact (A.D.isTest g).1.1.comp ((continuous_const.mul continuous_id).mul continuous_const)
  · exact (((A.D.isTest g).2.1.comp_homeomorph (Homeomorph.mulRight (j b.val))).comp_homeomorph
      (Homeomorph.mulLeft (j a.val)))

end Correction
end Coverage
end Langlands.Stabilization.Ordinary.RealizedLevels
