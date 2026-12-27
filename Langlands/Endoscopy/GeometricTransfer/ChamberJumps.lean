import Langlands.Endoscopy.GeometricTransfer.ChamberWalls
import Langlands.Endoscopy.GeometricTransfer.ChamberCuspidal
import Langlands.Endoscopy.GeometricTransfer.ChamberDecay

/-! # Common elliptic Taylor expansion from estimates at simple walls -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
open RayJet
universe u v w
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}

namespace EllipticFamily
variable (B : EllipticFamily charts)

def Outside (d : D) : Prop := ∀ z i, (B.piece i).weight d z = 0

/-- One bound on the derivatives in the nonelliptic charts, including their
extensions to the walls. -/
def Bound (x : A.Q) (N : ℕ) (t b : ℝ) : Prop := ∀ d, B.Outside d →
  ∀ j ≤ N, ∀ y : (charts d).E, ‖y‖ ≤ t → ‖iteratedFDeriv ℝ j ((charts d).extend x) y‖ ≤ b

theorem small [Finite D] {x : A.Q} (h : B.FlatOutside x) (N k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), B.Bound x N t (t ^ k) := by
  unfold Bound
  apply eventually_all.mpr
  intro d
  by_cases hd : B.Outside d
  · have hf := (charts d).flat x fun z => h d z (hd z)
    suffices ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ≤ N, ∀ y : (charts d).E, ‖y‖ ≤ t →
        ‖iteratedFDeriv ℝ j ((charts d).extend x) y‖ ≤ t ^ k from
      this.mono fun _ ht _ => ht
    simp only [← Finset.mem_Iic, eventually_all_finset]
    intro j _
    have flat : FlatThrough ((charts d).extend x) (j + k) := fun n _ => hf n
    obtain ⟨M, _, hm⟩ := flat.bound_ball ((charts d).smooth x) j (k + 1) (by omega)
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun t : ℝ => M * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul h₀
    filter_upwards [hm, hl.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with t ht h₁ hp y hy
    change 0 < t at hp
    refine (ht y hy).trans ?_
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h₁.le
  · exact Eventually.of_forall fun _ h' => (hd h').elim

end EllipticFamily

namespace EllipticPiece
attribute [local instance] group
variable (P : EllipticPiece charts)

/-- Extensions of the normalized regular function on the sectors through zero.
Only sectors used by the comparison and the regular rays carry information. -/
structure Sectors where
  walls : Walls P.base.E
  extend : Set walls.I → A.Q → P.base.E → ℂ
  smooth : ∀ c x, ContDiffAt ℝ ∞ (extend c x) 0
  regular : ∀ d z, P.weight d z ≠ 0 → P.coord d z ∈ walls.regular
  evaluates : ∀ d z, P.weight d z ≠ 0 → ∀ x : A.Q, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    A.tests.eval ((charts d).point z t) x =
      P.weight d z * extend (walls.sign (P.coord d z)) x (t • P.coord d z)

namespace Sectors
variable {P} (S : P.Sectors)

theorem read (d : D) (z : (charts d).Ω) (hw : P.weight d z ≠ 0) (x : A.Q) (n : ℕ) :
    ((charts d).ray z).read n x = P.weight d z *
      homogeneous (S.extend (S.walls.sign (P.coord d z)) x) n (P.coord d z) := by
  let v := P.coord d z
  let f := S.extend (S.walls.sign v) x
  have hf : ContDiffAt ℝ ∞ (fun t : ℝ => f (t • v)) 0 := by
    apply ContDiffAt.comp (f := fun t : ℝ => t • v) (g := f)
    · simpa [f] using S.smooth (S.walls.sign v) x
    · exact contDiffAt_id.smul contDiffAt_const
  refine (coeff_congr (((charts d).ray z).smooth x) (hf.const_smul (P.weight d z)) ?_ n).trans ?_
  · filter_upwards [((charts d).ray z).evaluates x, S.evaluates d z hw x] with t ht he
    exact ht.trans he
  · change coeff (fun t : ℝ => P.weight d z • f (t • v)) n =
      P.weight d z • homogeneous f n v
    rw [← line_coeff (S.smooth (S.walls.sign v) x) n v]
    simp only [coeff, iteratedDeriv_fun_const_smul (contDiffAt_infty.mp hf n)]
    exact smul_comm _ _ _

theorem common [FiniteDimensional ℝ P.base.E] (x : A.Q)
    (h : ∀ n c d, S.walls.Meet c d → iteratedFDeriv ℝ n (S.extend c x) 0 =
      iteratedFDeriv ℝ n (S.extend d x) 0) : P.Common x := by
  intro d z hw n
  let c := S.walls.sign (P.coord d z)
  suffices homogeneous (S.extend c x) n = homogeneous (P.base.extend x) n by
    rw [S.read d z hw x n, ← this]
  obtain ⟨v, hv⟩ := P.base.nonempty
  apply (homogeneous_analytic _ _).eq_of_eventuallyEq (homogeneous_analytic _ _) (z₀ := v)
  filter_upwards [P.base.openSet.mem_nhds hv] with u hu
  obtain ⟨e, w, hw', he, ht⟩ := P.translate 1 ⟨u, hu⟩
  have eq := ((charts e).ray w).read_multiple (P.base.ray ⟨u, hu⟩) x
    (P.weight e w * P.χ 1) (ht x) n
  have hd := S.walls.propagate (fun i => iteratedFDeriv ℝ n (S.extend i x) 0)
    (h n) (S.regular e w hw') (S.regular d z hw)
  have hc : homogeneous (S.extend (S.walls.sign (P.coord e w)) x) n =
      homogeneous (S.extend c x) n := by
    funext y
    rw [homogeneous, homogeneous, hd]
  rw [S.read e w hw' x n, P.base.read_ray, hc, he, map_one, map_one, mul_one] at eq
  exact mul_left_cancel₀ hw' eq

end Sectors
end EllipticPiece

namespace EllipticFamily
variable (B : EllipticFamily charts) {i : B.I} (S : (B.piece i).Sectors)

/-- Estimate for the difference of derivatives at one common simple wall,
allowing a pole of any fixed order. Required for arbitrary tests. -/
def Jump : Prop := ∀ c d, S.walls.Meet c d →
  ∃ v ∈ S.walls.simple, v ∈ closure (S.walls.sector c) ∧ v ∈ closure (S.walls.sector d) ∧
    ∀ (x : A.Q) (n : ℕ), ∃ (N k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : ℝ, 0 ≤ b → B.Bound x N t b →
        t ^ k * ‖iteratedFDeriv ℝ n (S.extend c x) (t • v) -
          iteratedFDeriv ℝ n (S.extend d x) (t • v)‖ ≤ C * b

variable [Finite D]

theorem adjacent (jump : B.Jump S) {x : A.Q} (hx : B.FlatOutside x) (n : ℕ)
    (c d : Set S.walls.I) (hcd : S.walls.Meet c d) :
    iteratedFDeriv ℝ n (S.extend c x) 0 = iteratedFDeriv ℝ n (S.extend d x) 0 := by
  obtain ⟨v, _, _, _, h⟩ := jump c d hcd
  obtain ⟨N, k, C, _, hC⟩ := h x n
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using h₀.smul (tendsto_const_nhds (x := v))
  have hR : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul h₀
  have hL (a : Set S.walls.I) :=
    ((S.smooth a x).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  apply le_of_tendsto_of_tendsto ((hL c).sub (hL d)).norm hR
  filter_upwards [B.small hx N (k + 1), hC, self_mem_nhdsWithin] with t hb he hp
  change 0 < t at hp
  apply (mul_le_mul_iff_right₀ (pow_pos hp k)).mp
  rw [← mul_left_comm C, ← pow_succ]
  exact he _ (by positivity) hb

theorem common [∀ j, FiniteDimensional ℝ (B.piece j).base.E]
    (T : ∀ j, (B.piece j).Sectors) (jump : ∀ j, B.Jump (T j))
    (x : A.Q) (hx : B.FlatOutside x) : ∀ j, (B.piece j).Common x :=
  fun j => (T j).common x (B.adjacent (T j) (jump j) hx)

end EllipticFamily
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
