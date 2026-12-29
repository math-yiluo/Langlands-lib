import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyJet

/-! # Chamber charts from invariant integral rows -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open ArchOrbital.Chamber RayJet Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w q
variable {A : ArchOrbital.{u,v,w}} {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P)

set_option maxHeartbeats 1200000

/-- Nonempty sectors of the imaginary roots singular at the chosen base. -/
abbrev Cell := {c : Set T.imaginaryWalls.I // (T.imaginaryWalls.sector c).Nonempty}

/-- The directions defining regular rays, including the non-imaginary root conditions. -/
def directions (c : T.Cell) : Set (R.cartanZeroLieAlgebra H) :=
  T.imaginaryWalls.sector c.val ∩ {z | ∀ i : Fin T.roots.card, rootCLM (T.root i) z ≠ 0}

theorem directions_open (c : T.Cell) : IsOpen (T.directions c) := by
  apply (T.imaginaryWalls.sector_open c.val).inter
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (rootCLM (T.root i)).continuous continuous_const

theorem directions_of_regular {c : T.Cell} {z : R.cartanZeroLieAlgebra H}
    (hs : z ∈ T.imaginaryWalls.sector c.val)
    (hr : T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈ R.rhoCoverRegularSet H P) :
    z ∈ T.directions c := by
  refine ⟨hs, fun i h => hr _ (T.positive i) ?_⟩
  rw [cartanRootCharacter_mul_rhoCoverExp T.connected T.cartan T.pos
    ((T.pos.1 _).mpr (.inl (T.positive i))), T.singular, ← rootCLM_apply, h,
    Complex.exp_zero, one_mul]

theorem directions_nonempty (c : T.Cell) : (T.directions c).Nonempty := by
  obtain ⟨v, hv⟩ := c.property
  have hd := dense_rhoCoverRegularSet_preimage_expChart T.connected T.cartan T.pos T.x
  obtain ⟨z, hz, hr⟩ := mem_closure_iff.mp (hd v) _ (T.imaginaryWalls.sector_open c.val) hv
  exact ⟨z, T.directions_of_regular hz hr⟩

theorem directions_regular (c : T.Cell) :
    ∀ᶠ z in 𝓝[T.directions c] 0,
      T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈ R.rhoCoverRegularSet H P := by
  obtain ⟨ρ, hp, hρ⟩ := exists_ball_chartRoot T.x
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Metric.ball_mem_nhds _ hp] with z hz hd β hb he
  rw [cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot T.connected T.cartan T.pos _ hb,
    chartRoot_eq_one_iff hρ hz hb, chartRoot_zero] at he
  obtain ⟨i, rfl⟩ := T.exists_index hb he.1
  exact hd.2 i he.2

theorem tends_directions {c : T.Cell} (v : T.directions c) :
    Tendsto (fun t : ℝ => t • v.val) (𝓝[>] 0) (𝓝[T.directions c] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Source.tends v.val, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨Walls.smul_sector ht v.property.1, fun i => ?_⟩
  rw [map_smul]
  exact smul_ne_zero (ne_of_gt ht) (v.property.2 i)

/-- Regular evaluations given by a fixed Cartan invariant integral with a nonzero
constant for each imaginary sector. The test map is continuous before taking the
orbital quotient. -/
structure Rows (T : Source R H P) (A : ArchOrbital.{u,v,w}) where
  test : A.tests.Test → schwartzSubmodule T.d
  continuous : Continuous[_, schwartzTopology T.d] test
  index : R.cartanZeroLieAlgebra H → A.tests.Index
  scale : T.Cell → ℂ
  ne : ∀ c, scale c ≠ 0
  eval : ∀ c (f : A.tests.Test), ∀ᶠ z in 𝓝[T.directions c] 0,
    A.tests.eval (index z) (A.proj f) = scale c * R.invariantIntegral H P T.ν (test f).val
      (T.x * R.rhoCoverExp T.connected T.cartan T.pos z)

namespace Rows
variable {T} (M : T.Rows A) (c : T.Cell)

/-- No continuity of this choice of representatives is needed. -/
def representative (x : A.Q) : A.tests.Test := (A.proj_surjective x).choose

theorem proj_representative (x : A.Q) : A.proj (representative x) = x :=
  (A.proj_surjective x).choose_spec

/-- Extension on the test space, prior to choice of quotient representatives. -/
def value (f : A.tests.Test) : R.cartanZeroLieAlgebra H → ℂ :=
  fun z => M.scale c • (T.extend c.val (M.test f)).value z

theorem smooth (f : A.tests.Test) : ContDiff ℝ ∞ (M.value c f) :=
  (T.extend c.val (M.test f)).contDiff.const_smul _

theorem agrees (f : A.tests.Test) : ∀ᶠ z in 𝓝[T.directions c] 0,
    M.value c f z = A.tests.eval (M.index z) (A.proj f) := by
  have h := (T.extend c.val (M.test f)).sectorValue
  filter_upwards [M.eval c f, T.directions_regular c,
    h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z he hr hs hz
  rw [he, hs hr hz.1, one_mul]
  rfl

theorem evaluates (f : A.tests.Test) (v : T.directions c) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    M.value c f (t • v.val) = A.tests.eval (M.index (t • v.val)) (A.proj f) :=
  (T.tends_directions v).eventually (M.agrees c f)

theorem continuous_value (n : ℕ) (v : T.directions c) :
    Continuous (fun f => homogeneous (M.value c f) n v.val) := by
  let := schwartzTopology T.d
  have h := (T.continuous_homogeneous (⟨v.val, v.property.1⟩ : T.imaginaryWalls.sector c.val)
    n v.val).comp M.continuous
  refine ((continuous_const (y := M.scale c)).smul h).congr ?_
  intro f
  let E := T.extend c.val (M.test f)
  change M.scale c • homogeneous E.value n v.val = _
  rw [← line_coeff E.contDiff.contDiffAt, ← line_coeff (M.smooth c f).contDiffAt]
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => E.value (t • v.val)) 0 :=
    E.contDiff.contDiffAt.comp 0 (contDiffAt_id.smul contDiffAt_const)
  change M.scale c • coeff (fun t : ℝ => E.value (t • v.val)) n =
    coeff (fun t : ℝ => M.scale c • E.value (t • v.val)) n
  simp only [coeff, iteratedDeriv_fun_const_smul (contDiffAt_infty.mp hd n)]
  exact smul_comm (M.scale c) (n.factorial : ℝ)⁻¹ _

theorem homogeneous_eq {f g : A.tests.Test} (h : A.proj f = A.proj g)
    (n : ℕ) (v : T.directions c) :
    homogeneous (M.value c f) n v.val = homogeneous (M.value c g) n v.val := by
  have hd (b : A.tests.Test) : ContDiffAt ℝ ∞ (fun t : ℝ => M.value c b (t • v.val)) 0 :=
    (M.smooth c b).contDiffAt.comp 0 (contDiffAt_id.smul contDiffAt_const)
  rw [← line_coeff (M.smooth c f).contDiffAt, ← line_coeff (M.smooth c g).contDiffAt]
  apply coeff_congr (hd f) (hd g)
  filter_upwards [M.evaluates c f v, M.evaluates c g v] with t hf hg
  exact hf.trans (h ▸ hg.symm)

/-- One chart of the orbital quotient per nonempty imaginary sector. -/
def chamber : A.Chamber where
  E := R.cartanZeroLieAlgebra H
  Ω := T.directions c
  openSet := T.directions_open c
  nonempty := T.directions_nonempty c
  point v t := M.index (t • v.val)
  extend x := M.value c (representative x)
  smooth x := (M.smooth c _).contDiffAt
  evaluates x v := by simpa only [proj_representative] using M.evaluates c (representative x) v
  continuous n v := (M.continuous_value c n v).congr fun f =>
    M.homogeneous_eq c (proj_representative _).symm n v

theorem chamber_agrees (x : A.Q) : ∀ᶠ z in 𝓝[T.directions c] 0,
    A.tests.eval (M.index z) x = (M.chamber c).extend x z := by
  filter_upwards [M.agrees c (representative x)] with z h
  rw [proj_representative] at h
  exact h.symm

/-- If all these chambers occur as outside charts, the whole Cartan is
available for comparisons on the higher split rank side of a jump. -/
theorem charted {D : Type} {charts : D → A.Chamber} (B : EllipticFamily charts)
    (h : ∀ c, ∃ d, B.Outside d ∧ charts d = M.chamber c) :
    T.Charted B (fun x => (M.test (representative x)).val) := by
  intro s hs
  let e : T.Cell := ⟨s, hs⟩
  obtain ⟨d, hd, he⟩ := h e
  refine ⟨d, hd, ?_⟩
  rw [he]
  refine ⟨LinearMap.id, fun x => ⟨(M.scale e)⁻¹, ?_⟩⟩
  filter_upwards [(T.extend s (M.test (representative x))).sectorValue] with z hz
  intro y hy hc
  unfold y
  rw [hz hy hc, one_mul]
  exact (inv_mul_cancel_left₀ (M.ne e) _).symm

end Rows
end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
