import Langlands.Endoscopy.Weighted.TransverseCuts
import Langlands.Endoscopy.Weighted.PairedRealization
import Langlands.Endoscopy.Weighted.CenterFlatIndex
import Langlands.Endoscopy.Weighted.PairedLeviCuts

/-! # Projected coroots in one-dimensional relative spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Submodule AddSubgroup

variable {ι : Type*} [PartialOrder ι] [OrderBot ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : LeviSpaces ι V}

namespace CenterPresentation.Realization
private theorem line_le {U Z : Submodule ℝ V} (hu : Module.finrank ℝ U = 1) (hz : Z ≠ ⊥)
    (hle : Z ≤ U) : U ≤ Z := by
  have : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.mpr hz
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hu]; exact Module.finrank_pos)).ge

variable {X W : Type*} [AddCommGroup X] [Module.Finite ℤ X] [AddCommGroup W] [Module ℚ W]
  {P : CenterPresentation ι X W} (R : P.Realization G)

include R in
theorem finite_of_line {L : ι} (hd : Module.finrank ℝ (G.relative L) = 1)
    {x : W} (hx : x ∈ P.lattice L) (hn : x ≠ 0) :
    (zmultiples x).IsFiniteRelIndex (P.lattice L) := by
  let A := span ℚ (zmultiples x : Set W)
  let B := (A.baseChange ℝ).map R.f
  have hb : B ≤ G.relative L := by
    rw [← R.image]
    exact R.le_iff.mpr (span_mono (show zmultiples x ≤ P.lattice L from zmultiples_le.mpr hx))
  have hne : B ≠ ⊥ := by
    intro h
    have ha : A ≤ ⊥ := by
      apply R.le_iff.mp
      rw [baseChange_bot, Submodule.map_bot]
      exact h.le
    exact hn (ha (subset_span (mem_zmultiples x)))
  apply P.finite_of_span
  apply R.le_iff.mp
  rw [R.image]
  exact line_le hd hne hb

end CenterPresentation.Realization

variable {D A B : BasedDatum} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
  {ψ : Isogeny A B}

namespace PairedCut
open InvariantFrame

omit [FiniteDimensional ℝ V] in
theorem eval_vector_rat (e : V ≃ₗ[ℝ] RealCocharacters D) (y : D.Y) (x : D.XQ) :
    e (vector e y) x = (D.pairing x (ratMap D.Y y) : ℝ) := by
  obtain ⟨s, w, hs, hw⟩ := clear_multiple x
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hs : (s : ℝ) ≠ 0)
  have h : (s : ℝ) * e (vector e y) x = e (vector e y) ((s : ℚ) • x) := by
    rw [map_smul, Rat.smul_def, Rat.cast_intCast]
  have hr := pairing_rat D w y
  rw [← hw, map_smul, LinearMap.smul_apply, smul_eq_mul] at hr
  rw [h, hw, eval_vector, ← Rat.cast_intCast (α := ℝ) s, ← Rat.cast_mul, hr, Rat.cast_intCast]

omit [FiniteDimensional ℝ V] in
theorem vector_push (e : V ≃ₗ[ℝ] RealCocharacters A) {x : A.Y} {y : B.Y}
    (h : ψ.push (ratMap A.Y x) = ratMap B.Y y) :
    vector e x = vector (e.trans (realPush ψ)) y := by
  apply (e.trans (realPush ψ)).injective
  apply LinearMap.ext
  intro t
  rw [eval_vector_rat]
  change e (vector e x) (ψ.pull t) = _
  rw [eval_vector_rat, ψ.transpose, h]

theorem coroot_multiples (ψ : Isogeny A B) (j : B.I) :
    ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧
      ψ.push (ratMap A.Y (m • A.datum.coroot (index ψ j))) = ratMap B.Y (n • B.datum.coroot j) := by
  let q := scale ψ j
  have hq : 0 < q := (scales ψ j).1
  refine ⟨q.den, q.num.natAbs, q.den_pos.ne', Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne', ?_⟩
  rw [map_nsmul, map_nsmul, push_coroot (scales ψ j), ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul, ← natCast_zsmul,
    Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le, map_zsmul]

end PairedCut

namespace PairedInterval
open InvariantFrame
variable [OrderTop ι] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ} (I : PairedInterval M ι)
  {e : V ≃ₗ[ℝ] RealCocharacters A}

omit [Finite Γ] in
private theorem mem_relations {S : Set D.I} {i : D.I} (hi : i ∈ S) :
    D.datum.coroot i ∈ centerRelations D σ S :=
  show D.datum.coroot i ∈ (_ ⊔ span ℤ (D.datum.coroot '' S) : Submodule ℤ D.Y) from
    Submodule.mem_sup_right (subset_span ⟨i, hi, rfl⟩)

theorem first_coroot_ne_zero (he : InvariantFrame ρ.first e) (h : InvariantCut ρ.first M.first)
    {L : ι} {i : A.I} (hi : i ∈ I.cuts₁.roots L) (hn : i ∉ M.first) :
    I.first.q (A.datum.coroot i) ≠ 0 := by
  intro hz
  let S := insert i M.first
  let T := originalSystem A ρ.first
  have hx : A.datum.coroot i ∈ I.first.relations ⊥ :=
    I.first.faithful L ⟨hz, mem_relations (σ := ρ.first) hi⟩
  have hb : I.first.center ⊥ = T.center M.first := by
    rw [I.first_center, Cuts.Z, I.cuts₁.base]
  have hle : T.center M.first ≤ T.center S := by
    intro χ hχ
    have hc : χ ∈ I.first.center ⊥ := hb.symm ▸ hχ
    refine ⟨hχ.1, fun j hj => ?_⟩
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact hc (Multiplicative.ofAdd _) hx
    · exact hχ.2 j hj
  have hf := (he.center_relIndex_iff he S M.first).mp (by
    rw [Subgroup.relIndex_eq_one.mpr hle]; decide)
  exact hn ((h.flat_le_iff e).mp hf (Set.mem_insert _ _))

/-- The vector whose length enters the transverse ordinary values. -/
def projectedCoroot (G : LeviSpaces ι V) (f : V ≃ₗ[ℝ] RealCocharacters D) (i : D.I) : V :=
  (G.flat ⊥).starProjection (vector f (D.datum.coroot i))

theorem rankOne_coroot (he : InvariantFrame ρ.first e) (h : InvariantCut ρ.first M.first)
    (hg : ∀ L, G.flat L = fixedFlat e ρ.first (I.pair L).first)
    {L : ι} (hd : Module.finrank ℝ (G.relative L) = 1) {j : B.I}
    (hj : j ∈ I.cuts₂.roots L) (hn : j ∉ M.second) :
    let i := PairedCut.index ψ j
    i ∈ I.cuts₁.roots L ∧ ∃ m n : ℕ,
      I.first.RankOne I.second L (A.datum.coroot i) (B.datum.coroot j) m n ∧
      m • projectedCoroot G e i = n • projectedCoroot G (e.trans (realPush ψ)) j := by
  let i := PairedCut.index ψ j
  have hi : i ∈ I.cuts₁.roots L := by
    change j ∈ (I.pair L).second at hj
    rw [PairedCut.second] at hj
    exact hj
  have hi' : i ∉ M.first := by rw [PairedCut.second] at hn; exact hn
  have hx := I.first_coroot_ne_zero he h hi hi'
  have hm : A.datum.coroot i ∈ I.first.relations L := mem_relations (σ := ρ.first) hi
  have ha : I.first.q (A.datum.coroot i) ∈ I.first.lattice L := ⟨_, hm, rfl⟩
  obtain ⟨m, n, hm0, hn0, heq⟩ := PairedCut.coroot_multiples ψ j
  have hv := PairedCut.vector_push e heq
  rw [map_nsmul, map_nsmul] at hv
  have hu : m • I.first.q (A.datum.coroot i) = n • I.second.q (B.datum.coroot j) := by
    rw [← map_nsmul I.first.q, ← map_nsmul I.second.q]
    exact congrArg M.relations.mkQ heq
  have hu0 : m • I.first.q (A.datum.coroot i) ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hm0) hx
  have hy : I.second.q (B.datum.coroot j) ≠ 0 := by
    intro hy
    rw [hu, hy, smul_zero] at hu0
    exact hu0 rfl
  have R := I.realization he hg
  refine ⟨hi, m, n, ⟨hm, mem_relations (σ := ρ.second) hj, hx, hy,
    R.finite_of_line hd ha hx, ?_, hm0, hn0, hu⟩, ?_⟩
  · have hf := R.finite_of_line hd ((I.first.lattice L).nsmul_mem ha m) hu0
    rw [hu] at hf
    constructor
    apply AddSubgroup.relIndex_ne_zero_trans _ (I.commensurable L).2.relIndex_ne_zero
    exact mt (AddSubgroup.relIndex_eq_zero_of_le_left
      (zmultiples_le.mpr ((zmultiples _).nsmul_mem (mem_zmultiples _) n))) hf.relIndex_ne_zero
  · unfold projectedCoroot
    rw [← map_nsmul (G.flat ⊥).starProjection, ← map_nsmul (G.flat ⊥).starProjection, hv]

theorem auxiliaryAt_coroot (he : InvariantFrame ρ.first e) (h : InvariantCut ρ.first M.first)
    (hg : ∀ L, G.flat L = fixedFlat e ρ.first (I.pair L).first)
    {L : ι} (hd : Module.finrank ℝ (G.relative L) = 1) {j : B.I}
    (hj : j ∈ I.cuts₂.roots L) (hn : j ∉ M.second)
    {Place : Type*} {J : Set Place → Node M.first → ℂ} {K : Set Place → Node M.second → ℂ}
    {W : Set Place} {z : ℂ}
    (ha : I.cuts₁.SingleRoot J W L (PairedCut.index ψ j)
      (z * ‖projectedCoroot G e (PairedCut.index ψ j)‖))
    (hb : I.cuts₂.SingleRoot K W L j (z * ‖projectedCoroot G (e.trans (realPush ψ)) j‖)) :
    I.AuxiliaryAt J K W L V := by
  obtain ⟨hi, m, n, hr, hv⟩ := I.rankOne_coroot he h hg hd hj hn
  exact Or.inr (Or.inr ⟨_, _, m, n, _, _, z, hi, hj, hr, hv, ha, hb⟩)

end PairedInterval
end Langlands.Endoscopy.Weighted
