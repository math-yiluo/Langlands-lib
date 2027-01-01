import Langlands.Endoscopy.GeometricTransfer.CentralCompatibility
import Langlands.Endoscopy.SimultaneousTransfer.StrongDensity
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal
import Langlands.Stabilization.Geometric.LocalCentralTransfer

/-! # The auxiliary central character from relative transfer factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted Ordinary.Local Langlands.Global Endoscopy.Global
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz AlgebraicGeometry.PointTopology CentralTranslation

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {L : SourceLevi X M} {V : StableSpace k}

/-- Matching central translations, with projection trivial on the auxiliary
kernel. Only the modulus at one matched pair needs to be compared. -/
structure TransferCentre (e : LocalWeightedDatum M (WeilAt k)) (C₀ : SourceCentre M) where
  Z : Subgroup (rationalPoints e.Y.H)
  central : Z.comap e.Y.E.project ≤ centralPoints e.Y.J
  π : Z.comap e.Y.E.project →* C₀.Z
  continuous : Continuous π
  kernel : ∀ c (z : Z.comap e.Y.E.project), z.val = e.Y.E.includeCenter c → π z = 1
  compatible : ∀ z : Z.comap e.Y.E.project,
    Compatible e.pair (C₀.pointOf (π z)) ⟨z.val, central z.property⟩
  base : e.pair.N.Pairs e.Y.E
  modulus : ∀ z, ‖(e.pair.A.Δ ((compatible z).pair base) : ℂ)‖ = ‖(e.pair.A.Δ base : ℂ)‖

namespace TransferCentre

variable {e : LocalWeightedDatum M (WeilAt k)} {C₀ : SourceCentre M} (B : TransferCentre e C₀)

abbrev lifts := B.Z.comap e.Y.E.project

private theorem scalar_congr {z z' : centralPoints M.G} {w w' : centralPoints e.Y.J}
    (h : Compatible e.pair z w) (h' : Compatible e.pair z' w') (hz : z = z') (hw : w = w') :
    h.scalar = h'.scalar := by
  cases hz
  cases hw
  rfl

theorem norm_scalar (z : B.lifts) : ‖((B.compatible z).scalar : ℂ)‖ = 1 := by
  have h := B.modulus z
  rw [(B.compatible z).factor, Units.val_mul, norm_mul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (e.pair.A.Δ B.base).ne_zero)
    (h.trans (one_mul _).symm)

/-- The scalar of simultaneous translation on the absolute factor. -/
def ratio : B.lifts →* Circle :=
  MonoidHom.mk' (fun z => ⟨((B.compatible z).scalar : ℂ),
    Metric.mem_sphere.mpr ((dist_zero_right _).trans (B.norm_scalar z))⟩) (by
      intro z w
      apply Circle.ext
      change ((B.compatible (z * w)).scalar : ℂ) = _ * _
      have h := scalar_congr (e := e) (B.compatible (z * w))
        ((B.compatible z).mul (B.compatible w)) (by rw [map_mul]; rfl) rfl
      rw [h, Compatible.scalar_mul]
      rfl)

theorem ratio_kernel (c : rationalPoints e.Y.E.C.toGrp) (z : B.lifts)
    (hz : z.val = e.Y.E.includeCenter c) :
    (B.ratio z : ℂ) = ((e.Y.S.χ c)⁻¹ : ℂˣ).val := by
  have h := scalar_congr (e := e) (B.compatible z) (kernel_compatible e.pair c)
    (by rw [B.kernel c z hz]; rfl) (Subtype.ext hz)
  exact congrArg Units.val (h.trans (kernel_scalar e.pair c B.base))

/-- Pull back the source character and divide by the factor ratio. -/
def full : FullCentre e.Y where
  Z := B.Z
  central := B.central
  ζ := (C₀.ζ.comp B.π) * B.ratio⁻¹
  restrict := by
    intro c z hz
    change ((C₀.ζ (B.π z) * (B.ratio z)⁻¹ : Circle) : ℂ)⁻¹ = _
    rw [B.kernel c z hz, map_one, one_mul, Circle.coe_inv, inv_inv, B.ratio_kernel c z hz]

theorem ratio_eq (z : B.lifts) :
    (B.ratio z : ℂ) = (B.full.ζ z : ℂ)⁻¹ * (C₀.ζ (B.π z) : ℂ) := by
  change _ = ((C₀.ζ (B.π z) * (B.ratio z)⁻¹ : Circle) : ℂ)⁻¹ * _
  rw [Circle.coe_mul, Circle.coe_inv, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]

theorem transfer (z : B.lifts) (x : M.tests.Q) :
    stableMap e.Y ⟨z.val, B.central z.property⟩ (e.transfer x) =
      (B.ratio z : ℂ) • e.transfer (invariantMap (C₀.measures (B.π z)) x) := by
  have hd : e.pair.rows.Determines := e.pair.A.determines M.d e.Y.s
    (fun r => NormData.consistent (e.pair.reps r)) stableLocal strongDensity e.Y.coherent e.Y.tori
  exact (B.compatible z).transfer (C₀.measures (B.π z)) hd e.matchesTests x

theorem matchesCentre {A : TargetLevi V e.Y} (N : MatchingLevi L e A) :
    N.MatchesCentre C₀ B.full := by
  intro z
  refine ⟨B.π z, fun r x => ?_⟩
  have h := congrArg (e.Y.tests.eval r.val) (B.transfer z x)
  erw [stable_eval, map_smul, smul_eq_mul, B.ratio_eq, mul_assoc] at h
  exact h

omit [CharZero k] in
private theorem source_fixed (C : SourceCentre M) (x : M.tests.Q) :
    ∀ᶠ z : C.Z in 𝓝 1, invariantMap (C.measures z) x = x := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  change HarmonicAnalysis.SchwartzBruhat (rationalPoints M.G) at f
  let : TotallyDisconnectedSpace (rationalPoints M.G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k M.G.X
  obtain ⟨K, -, hK⟩ := exists_isBiInvariant_schwartzBruhat f ⊤
  have ht : Tendsto (fun z : C.Z => z.val) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.tendsto 1
  filter_upwards [ht (K.1.isOpen.mem_nhds K.toSubgroup.one_mem)] with z hz
  have h : CentralTranslation.source M (C.pointOf z) f = f := by
    ext p
    change f (z.val * p) = f p
    simpa only [mul_one] using hK z.val hz 1 K.toSubgroup.one_mem p
  exact congrArg M.tests.classOf h

private theorem target_fixed (y : e.Y.tests.Q) :
    ∀ᶠ z : B.lifts in 𝓝 1, stableMap e.Y ⟨z.val, B.central z.property⟩ y = y := by
  obtain ⟨f, rfl⟩ := e.Y.tests.kernel.mkQ_surjective y
  obtain ⟨K, hK⟩ := auxiliary_uniform (Y := e.Y) f
  have ht : Tendsto (fun z : B.lifts => z.val) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.tendsto 1
  filter_upwards [ht (K.1.isOpen.mem_nhds K.toSubgroup.one_mem)] with z hz
  have h : CentralTranslation.stable e.Y ⟨z.val, B.central z.property⟩ f = f := by
    apply Subtype.ext
    funext p
    change f.val (z.val * p) = f.val p
    simpa only [mul_one] using hK z.val hz 1 K.toSubgroup.one_mem p
  exact congrArg e.Y.tests.classOf h

/-- One nonzero transfer detects the scalar on a neighbourhood of the identity. -/
theorem ratio_one (hne : e.transfer ≠ 0) : ∀ᶠ z in 𝓝 (1 : B.lifts), B.ratio z = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, e.transfer x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have ht : Tendsto B.π (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using B.continuous.tendsto 1
  filter_upwards [ht.eventually (source_fixed C₀ x), B.target_fixed (e.transfer x)] with z hs ht'
  have h := B.transfer z x
  rw [hs, ht'] at h
  exact Circle.ext (smul_left_injective ℂ hx (h.symm.trans (one_smul ℂ _).symm))

theorem smooth_of_ratio_one (h : ∀ᶠ z in 𝓝 (1 : B.lifts), B.ratio z = 1) :
    IsLocallyConstant B.full.ζ := by
  change IsLocallyConstant (fun z : B.lifts => C₀.ζ (B.π z) * (B.ratio z)⁻¹)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  have ht : Tendsto (fun w : B.lifts => w / z) (𝓝 z) (𝓝 1) := by
    simpa only [id_eq, div_self'] using (continuous_id.div_const z).tendsto z
  have hs := (IsLocallyConstant.iff_eventually_eq _).mp C₀.smooth (B.π z)
  filter_upwards [ht.eventually h, (B.continuous.tendsto z).eventually hs] with w hw he
  rw [map_div, div_eq_one] at hw
  rw [he, hw]

theorem smooth (hne : e.transfer ≠ 0) : IsLocallyConstant B.full.ζ :=
  B.smooth_of_ratio_one (B.ratio_one hne)

/-- Alternatively test the factor on one simultaneous central orbit. -/
theorem smooth_of_factor (x : e.pair.N.Pairs e.Y.E)
    (h : ∀ᶠ z in 𝓝 (1 : B.lifts), e.pair.A.Δ ((B.compatible z).pair x) = e.pair.A.Δ x) :
    IsLocallyConstant B.full.ζ := by
  apply B.smooth_of_ratio_one
  filter_upwards [h] with z hz
  have he := (B.compatible z).scalar_eq x
  rw [hz, mul_inv_cancel] at he
  exact Circle.ext (congrArg Units.val he)

end TransferCentre
end Langlands.Stabilization.Geometric
