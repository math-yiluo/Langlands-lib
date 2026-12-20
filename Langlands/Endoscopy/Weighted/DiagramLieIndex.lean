import Langlands.Endoscopy.Weighted.DiagramFolding

/-! # The symmetric centralizer root orbits for the Lie product -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootChart
variable (R : DiagramRootChart C K S)

def RootConjugate (j k : G.I) : Prop :=
  ∃ σ, ∀ y, G.datum.root' k y = G.datum.root' j (R.act σ y)

def RootSymmetric (j : G.I) : Prop :=
  ∃ σ, ∀ y, G.datum.root' j (R.act σ y) = -G.datum.root' j y

theorem RootConjugate.symmetric {R : DiagramRootChart C K S} {j k : G.I}
    (h : R.RootConjugate j k) (hk : R.RootSymmetric k) : R.RootSymmetric j := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := hk
  refine ⟨σ * τ * σ⁻¹, fun y => ?_⟩
  have he := hτ (R.act σ⁻¹ y)
  rw [hσ, hσ, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at he
  exact he

theorem Represents.conjugate {R : DiagramRootChart C K S} {i : R.Index} {j k : G.I}
    (h : R.Represents i j) (hc : R.RootConjugate j k) : R.Covers i k := by
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨σ, ?_⟩
  rcases h with h | h
  · exact Or.inl fun y => (hσ y).trans (h _)
  · exact Or.inr fun y => (hσ y).trans (h _)

theorem field_iff {i : R.Index} {j : G.I} (h : R.Represents i j) (x : K) :
    x ∈ R.rootField i ↔ ∀ σ, (∀ y, G.datum.root' j (R.act σ⁻¹ y) = G.datum.root' j y) →
      (σ : K ≃ₐ[F] K) x = x := by
  rw [R.mem_rootField_iff]
  rcases h with h | h
  · simp only [h]
  · simp only [h, mul_right_inj' (by decide : (2 : ℤ) ≠ 0)]

end DiagramRootChart

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

/-- Representatives in the centralizer itself. The nontriviality test
uses its coroot, and symmetry is tested on its root. -/
abbrev LieIndex := {j : G.I // (q.s (C.g (G.datum.coroot j))).toMul ≠ 1 ∧
  R.RootSymmetric j ∧ ∃ i, R.Represents i j}

def index (j : q.LieIndex) : R.Index := j.property.2.2.choose

theorem represents (j : q.LieIndex) : R.Represents (q.index j) j.val := j.property.2.2.choose_spec

theorem symmetric (j : q.LieIndex) : R.Symmetric (q.index j) :=
  (R.symmetric_iff (q.represents j)).mpr j.property.2.1

variable [CharZero K] (ε : rationalPoints S.toGrp) (h : DiagramFolding C)
  (hc : HasDiagramCentralizerRoots C (R.point ε))
  (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)

include h hc in
theorem active (j : q.LieIndex) : (q.factor (q.index j)).active (R.value ε (q.index j)) :=
  (h.active_iff ε hc q (q.represents j)).mpr j.property.1

include h hc in
theorem index_injective : Function.Injective q.index := by
  intro j k he
  apply Subtype.ext
  have hj := q.represents j
  rw [he] at hj
  exact h.unique ε hc hj (q.represents k)

include h hc ha in
theorem mem_index_iff (i : R.Index) : i ∈ Set.range q.index ↔
    (q.factor i).active (R.value ε i) ∧ R.Symmetric i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨q.active ε h hc j, q.symmetric j⟩
  · rintro ⟨hact, hsym⟩
    obtain ⟨j, ⟨hj, hn⟩, _⟩ := (h.active_iff_existsUnique ε hc q i).mp hact
    let k : q.LieIndex := ⟨j, hn, (R.symmetric_iff hj).mp hsym, i, hj⟩
    exact ⟨k, R.cover_unique ha (q.represents k).covers hj.covers⟩

include h hc ha in
/-- Existence and uniqueness of a representative for every symmetric
orbit outside the kernel of the dual point on coroots. -/
theorem existsUnique_lieIndex
    (hg : ∀ σ j, ∃ k, (∀ y, G.datum.root' k y = G.datum.root' j (R.act σ y)) ∧
      G.datum.coroot k = R.act σ⁻¹ (G.datum.coroot j))
    (hs : ∀ σ j, q.s (C.g (R.act σ (G.datum.coroot j))) = q.s (C.g (G.datum.coroot j)))
    (j : G.I) (hn : (q.s (C.g (G.datum.coroot j))).toMul ≠ 1) (hj : R.RootSymmetric j) :
    ∃! k : q.LieIndex, R.RootConjugate k.val j := by
  obtain ⟨i, σ, hi⟩ := R.exists_cover ε hc j
  obtain ⟨k, hk, hcor⟩ := hg σ⁻¹ j
  have hconj : R.RootConjugate k j := by
    refine ⟨σ, fun y => ?_⟩
    rw [hk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hrep : R.Represents i k := by
    rcases hi with hi | hi
    · left; intro y
      rw [hk, hi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    · right; intro y
      rw [hk, hi, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  have hne : (q.s (C.g (G.datum.coroot k))).toMul ≠ 1 := by rw [hcor, hs]; exact hn
  let l : q.LieIndex := ⟨k, hne, hconj.symmetric hj, i, hrep⟩
  refine ⟨l, hconj, fun m hm => ?_⟩
  exact q.index_injective ε h hc (R.cover_unique ha ((q.represents m).conjugate hm)
    ((q.represents l).conjugate hconj))

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
