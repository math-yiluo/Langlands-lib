import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-!
# The Lie algebra of a linear real reductive group is reductive

A finite-dimensional real Lie algebra with a positive definite symmetric bilinear form `B` and
an involutive map
`θ` such that `B ⁅x, y⁆ z = B y ⁅θ x, z⁆` is reductive: the orthogonal complement of an ideal
is an ideal complementary to it, so the radical is central, and the Lie algebra is the sum of
its centre and its derived ideal. The Lie algebra of a linear real reductive group, with the
symmetrized trace form of `†` and `θ = †`, satisfies these hypotheses.
-/

noncomputable section

open LieAlgebra LieModule

set_option autoImplicit false

namespace Langlands.Algebra

/-! ## Lie algebras with a positive adjoint-invariant form -/

section PositiveAdjoint

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A positive definite symmetric bilinear form `B` on a real Lie algebra for which the
adjoint of `ad x` is `ad (θ x)`, for an involutive map `θ`. -/
structure IsPositiveAdjointForm (B : LinearMap.BilinForm ℝ L) (θ : L → L) : Prop where
  pos : ∀ x : L, x ≠ 0 → 0 < B x x
  symm : ∀ x y : L, B x y = B y x
  lie : ∀ x y z : L, B ⁅x, y⁆ z = B y ⁅θ x, z⁆
  invol : ∀ x : L, θ (θ x) = x

namespace IsPositiveAdjointForm

variable {B : LinearMap.BilinForm ℝ L} {θ : L → L} (h : IsPositiveAdjointForm B θ)
include h

/-- The orthogonal complement of an ideal is an ideal. -/
def orthogonalIdeal (I : LieIdeal ℝ L) : LieIdeal ℝ L :=
  { B.orthogonal (I : Submodule ℝ L) with
    lie_mem := fun {x m} hm n hn => by
      have hx : ⁅θ x, n⁆ ∈ I := I.lie_mem hn
      have := h.lie (θ x) n m
      rw [h.invol] at this
      rw [← this]
      exact hm _ hx }

omit [FiniteDimensional ℝ L] in
theorem mem_orthogonalIdeal {I : LieIdeal ℝ L} {m : L} :
    m ∈ h.orthogonalIdeal I ↔ ∀ n ∈ I, B n m = 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ L] in
/-- An element of an ideal orthogonal to it vanishes. -/
theorem eq_zero_of_mem_of_mem_orthogonalIdeal {I : LieIdeal ℝ L} {x : L} (hx : x ∈ I)
    (hx' : x ∈ h.orthogonalIdeal I) : x = 0 := by
  by_contra hne
  exact (h.pos x hne).ne' (hx' x hx)

/-- Every element is the sum of an element of an ideal and one of its orthogonal ideal. -/
theorem exists_add_mem_orthogonalIdeal (I : LieIdeal ℝ L) (x : L) :
    ∃ a ∈ I, ∃ b ∈ h.orthogonalIdeal I, x = a + b := by
  have hrefl : B.IsRefl := fun x y hxy => by rw [h.symm]; exact hxy
  have hc : IsCompl (I : Submodule ℝ L) (B.orthogonal (I : Submodule ℝ L)) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl, Submodule.disjoint_def]
    intro y hy hy'
    exact h.eq_zero_of_mem_of_mem_orthogonalIdeal (I := I) hy hy'
  have hx : x ∈ (I : Submodule ℝ L) ⊔ B.orthogonal (I : Submodule ℝ L) := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  exact ⟨a, ha, b, hb, hab.symm⟩

omit [FiniteDimensional ℝ L] in
/-- The bracket of an ideal with its orthogonal ideal vanishes. -/
theorem lie_eq_zero_of_mem_orthogonalIdeal {I : LieIdeal ℝ L} {a b : L} (ha : a ∈ I)
    (hb : b ∈ h.orthogonalIdeal I) : ⁅a, b⁆ = 0 :=
  h.eq_zero_of_mem_of_mem_orthogonalIdeal (I := I)
    (by rw [← lie_skew, neg_mem_iff]; exact I.lie_mem ha) ((h.orthogonalIdeal I).lie_mem hb)

/-- The radical is central. -/
theorem radical_le_center : radical ℝ L ≤ center ℝ L := by
  set r := radical ℝ L
  set D : LieIdeal ℝ L := ⁅r, r⁆
  have hDr : D ≤ r := LieSubmodule.lie_le_right r r
  have hD : D ≤ ⁅D, D⁆ := by
    change LieSubmodule.lieSpan ℝ L {m | ∃ (x : r) (n : r), ⁅(x : L), (n : L)⁆ = m} ≤ ⁅D, D⁆
    rw [LieSubmodule.lieSpan_le]
    rintro _ ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
    obtain ⟨d, hd, c, hc, rfl⟩ := h.exists_add_mem_orthogonalIdeal D x
    obtain ⟨d', hd', c', hc', rfl⟩ := h.exists_add_mem_orthogonalIdeal D y
    have hcr : c ∈ r := by
      have : c = (d + c) - d := by abel
      rw [this]; exact sub_mem hx (hDr hd)
    have hcr' : c' ∈ r := by
      have : c' = (d' + c') - d' := by abel
      rw [this]; exact sub_mem hy (hDr hd')
    have h1 : ⁅d, c'⁆ = 0 := h.lie_eq_zero_of_mem_orthogonalIdeal hd hc'
    have h2 : ⁅c, d'⁆ = 0 := by
      rw [← lie_skew, h.lie_eq_zero_of_mem_orthogonalIdeal hd' hc, neg_zero]
    have h3 : ⁅c, c'⁆ = 0 :=
      h.eq_zero_of_mem_of_mem_orthogonalIdeal (I := D)
        (LieSubmodule.lie_mem_lie hcr hcr') ((h.orthogonalIdeal D).lie_mem hc')
    change ⁅d + c, d' + c'⁆ ∈ (⁅D, D⁆ : LieIdeal ℝ L)
    rw [add_lie, lie_add, lie_add, h1, h2, h3, add_zero, add_zero, add_zero]
    exact LieSubmodule.lie_mem_lie hd hd'
  have hDD : ⁅D, D⁆ = D := le_antisymm (LieSubmodule.lie_le_right D D) hD
  have hseries : ∀ k : ℕ, derivedSeriesOfIdeal ℝ L (k + 1) r = D := by
    intro k
    induction k with
    | zero => rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    | succ k ih => rw [derivedSeriesOfIdeal_succ, ih, hDD]
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℝ r
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  have hD0 : D = ⊥ := by
    rw [← hseries k, eq_bot_iff, ← hk]
    exact derivedSeriesOfIdeal_le le_rfl k.le_succ
  intro x hx
  rw [mem_maxTrivSubmodule]
  intro w
  obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_add_mem_orthogonalIdeal r w
  have ha0 : ⁅a, x⁆ = 0 := by
    have : ⁅a, x⁆ ∈ D := LieSubmodule.lie_mem_lie ha hx
    rwa [hD0, LieSubmodule.mem_bot] at this
  have hb0 : ⁅b, x⁆ = 0 := by
    rw [← lie_skew, h.lie_eq_zero_of_mem_orthogonalIdeal hx hb, neg_zero]
  rw [add_lie, ha0, hb0, add_zero]

/-- The radical is the centre. -/
theorem hasCentralRadical : HasCentralRadical ℝ L :=
  ⟨le_antisymm h.radical_le_center (center_le_radical ℝ L)⟩

/-- Every element is the sum of a central element and an element of the derived ideal. -/
theorem exists_add_mem_center_mem_derived (x : L) :
    ∃ c ∈ center ℝ L, ∃ d ∈ (⁅(⊤ : LieIdeal ℝ L), ⊤⁆ : LieIdeal ℝ L), x = c + d := by
  set I : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), ⊤⁆
  obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_add_mem_orthogonalIdeal I x
  refine ⟨b, ?_, a, ha, add_comm a b⟩
  rw [mem_maxTrivSubmodule]
  intro w
  exact h.eq_zero_of_mem_of_mem_orthogonalIdeal (I := I)
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top w) (LieSubmodule.mem_top b))
    ((h.orthogonalIdeal I).lie_mem hb)

end IsPositiveAdjointForm

end PositiveAdjoint

end Langlands.Algebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing


variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- The symmetrized trace form of `†` restricted to the Lie algebra of `G`. -/
def lieAlgebraDaggerTraceForm : LinearMap.BilinForm ℝ R.lieAlgebra :=
  (involutionTraceForm R.dagger).compl₁₂ R.lieAlgebra.toSubmodule.subtype
    R.lieAlgebra.toSubmodule.subtype

theorem lieAlgebraDaggerTraceForm_apply (X Y : R.lieAlgebra) :
    R.lieAlgebraDaggerTraceForm X Y = involutionTraceForm R.dagger (X : 𝔸) (Y : 𝔸) :=
  rfl

/-- The symmetrized trace form of `†` and `†` itself make the Lie algebra of `G` a Lie algebra
with a positive adjoint-invariant form. -/
theorem isPositiveAdjointForm_lieAlgebraDaggerTraceForm :
    Langlands.Algebra.IsPositiveAdjointForm R.lieAlgebraDaggerTraceForm R.daggerLie where
  pos X hX := by
    rw [lieAlgebraDaggerTraceForm_apply]
    exact involutionTraceForm_self_pos R.dagger_isPositive
      (fun h => hX (Subtype.ext h))
  symm X Y := involutionTraceForm_comm _ _ _
  lie X Y Z := by
    rw [lieAlgebraDaggerTraceForm_apply, lieAlgebraDaggerTraceForm_apply,
      LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket, coe_daggerLie, map_sub, LinearMap.sub_apply,
      involutionTraceForm_mul_left, involutionTraceForm_mul_right, map_sub]
  invol X := Subtype.ext (R.dagger.apply_apply _)

/-- **The Lie algebra of a linear real reductive group is reductive**: its radical is its
centre. -/
theorem hasCentralRadical_lieAlgebra : HasCentralRadical ℝ R.lieAlgebra :=
  R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm.hasCentralRadical

/-- Every element of the Lie algebra of `G` is a central element plus an element of the
derived ideal. -/
theorem exists_add_mem_center_mem_derived (X : R.lieAlgebra) :
    ∃ C ∈ center ℝ R.lieAlgebra,
      ∃ D ∈ (⁅(⊤ : LieIdeal ℝ R.lieAlgebra), ⊤⁆ : LieIdeal ℝ R.lieAlgebra), X = C + D :=
  R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm.exists_add_mem_center_mem_derived X

end RealReductiveGroup

end Langlands.RealReductive
