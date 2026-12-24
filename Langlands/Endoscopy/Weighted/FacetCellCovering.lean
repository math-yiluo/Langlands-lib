import Langlands.Endoscopy.Weighted.FacetNormalizerCells
import Langlands.Endoscopy.Weighted.FacetFaceRadical

/-! # Parabolic cells: covering, paired representatives and orbit comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Selection

/-- From a finite family of sets covering two types, in which two members meet only
when they are equal and equality of members is the same on both sides, select a
subfamily partitioning both types: keep the first index of each set. -/
theorem exists_common_partition {α β : Type*} {m : ℕ} (X : Fin m → Set α) (X' : Fin m → Set β)
    (hX : ∀ a, ∃ j, a ∈ X j) (hX' : ∀ a, ∃ j, a ∈ X' j)
    (hd : ∀ j j' a, a ∈ X j → a ∈ X j' → X j = X j')
    (hd' : ∀ j j' a, a ∈ X' j → a ∈ X' j' → X' j = X' j')
    (he : ∀ j j', X j = X j' ↔ X' j = X' j') :
    ∃ (b : ℕ) (s : Fin b → Fin m), (∀ a, ∃! j, a ∈ X (s j)) ∧ ∀ a, ∃! j, a ∈ X' (s j) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun j => ∀ j' < j, X j' ≠ X j
  have hmin : ∀ j, ∃ j₀ ∈ S, X j₀ = X j := by
    intro j
    let T : Finset (Fin m) := Finset.univ.filter fun j' => X j' = X j
    have hT : T.Nonempty := ⟨j, by simp [T]⟩
    have hm : X (T.min' hT) = X j := (Finset.mem_filter.mp (T.min'_mem hT)).2
    refine ⟨T.min' hT, ?_, hm⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j' hj' e
    have hj'T : j' ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e, hm]
    exact absurd (T.min'_le j' hj'T) (not_le.mpr hj')
  have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, X j₁ = X j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ e
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact absurd e (h₂ j₁ h)
    · exact h
    · exact absurd e.symm (h₁ j₂ h)
  let ε := Fintype.equivFin {j // j ∈ S}
  refine ⟨Fintype.card {j // j ∈ S}, fun j => (ε.symm j).val, ?_, ?_⟩
  · intro a
    obtain ⟨j, hj⟩ := hX a
    obtain ⟨j₀, hj₀, e⟩ := hmin j
    refine ⟨ε ⟨j₀, hj₀⟩, ?_, ?_⟩
    · show a ∈ X (ε.symm (ε ⟨j₀, hj₀⟩)).val
      rw [Equiv.symm_apply_apply, e]
      exact hj
    · intro y hy
      have hy' : X (ε.symm y).val = X j₀ := hd _ _ a hy (by rw [e]; exact hj)
      exact ε.symm_apply_eq.mp (Subtype.ext (hinj _ (ε.symm y).property _ hj₀ hy'))
  · intro a
    obtain ⟨j, hj⟩ := hX' a
    obtain ⟨j₀, hj₀, e⟩ := hmin j
    have e' : X' j₀ = X' j := (he _ _).1 e
    refine ⟨ε ⟨j₀, hj₀⟩, ?_, ?_⟩
    · show a ∈ X' (ε.symm (ε ⟨j₀, hj₀⟩)).val
      rw [Equiv.symm_apply_apply, e']
      exact hj
    · intro y hy
      have hy' : X (ε.symm y).val = X j₀ :=
        (he _ _).2 (hd' _ _ a hy (by rw [e']; exact hj))
      exact ε.symm_apply_eq.mp (Subtype.ext (hinj _ (ε.symm y).property _ hj₀ hy'))

end Selection

section Cells

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v w₁ w₂ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

/-- Radical points can be moved to the right of a Levi point. -/
theorem unipotent_mul_levi (l : rationalPoints J.L.G) (b : rationalPoints J.U) :
    ∃ c : rationalPoints J.U, J.unipotent b * rationalPoints.map J.l l =
      rationalPoints.map J.l l * J.unipotent c := by
  obtain ⟨c, hc⟩ := J.levi_mul_unipotent l⁻¹ b
  refine ⟨c, ?_⟩
  rw [map_inv] at hc
  calc J.unipotent b * rationalPoints.map J.l l
      = rationalPoints.map J.l l * ((rationalPoints.map J.l l)⁻¹ * J.unipotent b) *
          rationalPoints.map J.l l := by group
    _ = rationalPoints.map J.l l * (J.unipotent c * (rationalPoints.map J.l l)⁻¹) *
          rationalPoints.map J.l l := by rw [hc]
    _ = rationalPoints.map J.l l * J.unipotent c := by group

/-- The products of a Levi point and a radical point form a subgroup. -/
def leviRadical : Subgroup (rationalPoints Y.C.G) where
  carrier := {g | ∃ l b, rationalPoints.map J.l l * J.unipotent b = g}
  one_mem' := ⟨1, 1, by rw [map_one, map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨l₁, b₁, rfl⟩ ⟨l₂, b₂, rfl⟩
    obtain ⟨c, hc⟩ := J.unipotent_mul_levi l₂ b₁
    refine ⟨l₁ * l₂, c * b₂, ?_⟩
    rw [map_mul, map_mul]
    calc rationalPoints.map J.l l₁ * rationalPoints.map J.l l₂ * (J.unipotent c * J.unipotent b₂)
        = rationalPoints.map J.l l₁ * (rationalPoints.map J.l l₂ * J.unipotent c) *
            J.unipotent b₂ := by group
      _ = rationalPoints.map J.l l₁ * (J.unipotent b₁ * rationalPoints.map J.l l₂) *
            J.unipotent b₂ := by rw [hc]
      _ = rationalPoints.map J.l l₁ * J.unipotent b₁ *
            (rationalPoints.map J.l l₂ * J.unipotent b₂) := by group
  inv_mem' := by
    rintro _ ⟨l, b, rfl⟩
    obtain ⟨c, hc⟩ := J.unipotent_mul_levi l⁻¹ b⁻¹
    refine ⟨l⁻¹, c, ?_⟩
    rw [mul_inv_rev, ← map_inv, ← map_inv, hc]

theorem mem_leviRadical {g : rationalPoints Y.C.G} :
    g ∈ J.leviRadical ↔ ∃ l b, rationalPoints.map J.l l * J.unipotent b = g := Iff.rfl

variable (U : Y.At Z)

theorem mem_cell_iff {n g : rationalPoints Y.C.G} :
    g ∈ J.cell U n ↔ ∃ p ∈ J.leviRadical, n⁻¹ * (p⁻¹ * g) ∈ U.compact.K := by
  constructor
  · rintro ⟨l, b, h⟩
    exact ⟨_, ⟨l, b, rfl⟩, h⟩
  · rintro ⟨_, ⟨l, b, rfl⟩, h⟩
    exact ⟨l, b, h⟩

theorem self_mem_cell (n : rationalPoints Y.C.G) : n ∈ J.cell U n :=
  (J.mem_cell_iff U).2 ⟨1, J.leviRadical.one_mem, by
    rw [inv_one, one_mul, inv_mul_cancel]
    exact U.compact.K.one_mem⟩

/-- A point of a cell has the same cell: the cells are the double cosets `Q n K`. -/
theorem cell_eq_of_mem {n g : rationalPoints Y.C.G} (h : g ∈ J.cell U n) :
    J.cell U g = J.cell U n := by
  obtain ⟨p₀, hp₀, hk₀⟩ := (J.mem_cell_iff U).1 h
  ext y
  rw [J.mem_cell_iff U, J.mem_cell_iff U]
  constructor
  · rintro ⟨p, hp, hk⟩
    refine ⟨p * p₀, J.leviRadical.mul_mem hp hp₀, ?_⟩
    have e : n⁻¹ * ((p * p₀)⁻¹ * y) = n⁻¹ * (p₀⁻¹ * g) * (g⁻¹ * (p⁻¹ * y)) := by group
    rw [e]
    exact U.compact.K.mul_mem hk₀ hk
  · rintro ⟨p, hp, hk⟩
    refine ⟨p * p₀⁻¹, J.leviRadical.mul_mem hp (J.leviRadical.inv_mem hp₀), ?_⟩
    have e : g⁻¹ * ((p * p₀⁻¹)⁻¹ * y) = (n⁻¹ * (p₀⁻¹ * g))⁻¹ * (n⁻¹ * (p⁻¹ * y)) := by group
    rw [e]
    exact U.compact.K.mul_mem (U.compact.K.inv_mem hk₀) hk

/-- Two cells meeting in a point coincide. -/
theorem cell_eq_of_mem_of_mem {n₁ n₂ g : rationalPoints Y.C.G} (h₁ : g ∈ J.cell U n₁)
    (h₂ : g ∈ J.cell U n₂) : J.cell U n₁ = J.cell U n₂ :=
  (J.cell_eq_of_mem U h₁).symm.trans (J.cell_eq_of_mem U h₂)

/-- The cells of two motions of `v` coincide exactly when a rational point of the
parabolic carries the first target to the second. -/
theorem cell_eq_iff {n₁ n₂ : rationalPoints Y.C.G} (h₁ : Y.C.Carries v w₁ n₁)
    (h₂ : Y.C.Carries v w₂ n₂) :
    J.cell U n₁ = J.cell U n₂ ↔
      ∃ l b, Y.C.Carries w₁ w₂ (rationalPoints.map J.l l * J.unipotent b) := by
  constructor
  · intro he
    have hn : n₂ ∈ J.cell U n₁ := he ▸ J.self_mem_cell U n₂
    obtain ⟨_, ⟨l, b, rfl⟩, hk⟩ := (J.mem_cell_iff U).1 hn
    refine ⟨l, b, ?_⟩
    have hc := Chart.carries_self_iff.2 ((U.full _).1 hk)
    have h₃ := (h₂.symm.trans hc).trans h₁
    have e : n₁ * (n₁⁻¹ * ((rationalPoints.map J.l l * J.unipotent b)⁻¹ * n₂) * n₂⁻¹) =
        (rationalPoints.map J.l l * J.unipotent b)⁻¹ := by group
    rw [e] at h₃
    have h₄ := h₃.symm
    rwa [inv_inv] at h₄
  · rintro ⟨l, b, hq⟩
    have hn : n₂ ∈ J.cell U n₁ := by
      refine (J.mem_cell_iff U).2 ⟨_, ⟨l, b, rfl⟩, ?_⟩
      exact (U.full _).2 (Chart.carries_self_iff.1 ((h₂.trans hq.symm).trans h₁.symm))
    exact (J.cell_eq_of_mem U hn).symm

end Inherited.Parabolic
end Cells

/-- One field: finitely many integral elements realizing cell targets in the
chart and in the enclosing chart have parabolic cells `Q(F) n_j G_v` covering
`G(F)` (the classical decomposition `N^L\N/(N ∩ G_v) ≅ Q\G/G_v` of
Waldspurger C, proof of Lemma 3.11, without its uniqueness). -/
def CellCoveringStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
      (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀),
    ∃ (b : ℕ) (c : Fin b → CellTarget t t₀ v) (n : Fin b → rationalPoints Y.C.G),
      (∀ j, (c j).Realizes i (n j)) ∧ ∀ g, ∃ j, g ∈ J.cell U (n j)

/-- Two fields: a realization of a cell target in either field can be replaced,
without changing its parabolic cell, by one of a cell target realized in both
fields; the targets are related by a rational point of the parabolic (the map
`n ↦ n_F` of Waldspurger C, §§3.8–3.9). -/
def PairedRealizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    (∀ (c : CellTarget t t₀ v) (n : rationalPoints Y.C.G), c.Realizes i n →
      ∃ (c' : CellTarget t t₀ v) (m : rationalPoints Y.C.G) (m' : rationalPoints Y'.C.G),
        c'.Realizes i m ∧ c'.Realizes i' m' ∧
          ∃ l b, Y.C.Carries c.target c'.target (rationalPoints.map J.l l * J.unipotent b)) ∧
    ∀ (c : CellTarget t t₀ v) (n' : rationalPoints Y'.C.G), c.Realizes i' n' →
      ∃ (c' : CellTarget t t₀ v) (m : rationalPoints Y.C.G) (m' : rationalPoints Y'.C.G),
        c'.Realizes i m ∧ c'.Realizes i' m' ∧
          ∃ l b, Y'.C.Carries c.target c'.target (rationalPoints.map J'.l l * J'.unipotent b)

/-- Two fields: for two cell targets realized in both fields, a rational point of
the parabolic carries the first target to the second in one field exactly when
this holds in the other (the map `n ↦ n_F` of Waldspurger C, §§3.8–3.9, respects
the Levi normalizers). -/
def CellOrbitComparisonStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    ∀ (c₁ c₂ : CellTarget t t₀ v) (n₁ n₂ : rationalPoints Y.C.G)
      (n₁' n₂' : rationalPoints Y'.C.G),
      c₁.Realizes i n₁ → c₂.Realizes i n₂ → c₁.Realizes i' n₁' → c₂.Realizes i' n₂' →
      ((∃ l b, Y.C.Carries c₁.target c₂.target (rationalPoints.map J.l l * J.unipotent b)) ↔
        ∃ l b, Y'.C.Carries c₁.target c₂.target (rationalPoints.map J'.l l * J'.unipotent b))

/-- The covering in each field, the paired representatives and the orbit
comparison give the paired normalizer representatives of the parabolic cells. -/
theorem normalizerCells_of_covering (hA : CellCoveringStatement.{i,x,y,r,u,w})
    (hA' : CellCoveringStatement.{i,x,y,r,u',w})
    (hB : PairedRealizationStatement.{i,x,y,r,u,u',w})
    (hC : CellOrbitComparisonStatement.{i,x,y,r,u,u',w}) :
    NormalizerCellsStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v N
    hN hD h₀e h₀v₀ h₀v he hv₀ hv Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' J J' U U' i i'
  obtain ⟨b, c, n, hc, hcov⟩ := hA hN hD h₀e h₀v₀ h₀v he hv₀ hv J U i
  obtain ⟨b', d, p, hd, hcov'⟩ := hA' hN hD h₀e h₀v₀ h₀v he hv₀ hv J' U' i'
  obtain ⟨hB₁, hB₂⟩ := hB hN hD h₀e h₀v₀ h₀v he hv₀ hv J J' U U' i i'
  have hC' := hC hN hD h₀e h₀v₀ h₀v he hv₀ hv J J' U U' i i'
  choose c₁ m₁ m₁' hm₁ hm₁' hq₁ using fun j => hB₁ (c j) (n j) (hc j)
  choose c₂ m₂ m₂' hm₂ hm₂' hq₂ using fun j => hB₂ (d j) (p j) (hd j)
  let E : Fin (b + b') → CellTarget t t₀ v := Fin.append c₁ c₂
  let M : Fin (b + b') → rationalPoints Y.C.G := Fin.append m₁ m₂
  let M' : Fin (b + b') → rationalPoints Y'.C.G := Fin.append m₁' m₂'
  have hE : ∀ j, (E j).Realizes i (M j) ∧ (E j).Realizes i' (M' j) := by
    intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [E, M, M', Fin.append_left]
      exact ⟨hm₁ j, hm₁' j⟩
    | right j =>
      simp only [E, M, M', Fin.append_right]
      exact ⟨hm₂ j, hm₂' j⟩
  have covF : ∀ g, ∃ j, g ∈ J.cell U (M j) := by
    intro g
    obtain ⟨j, hj⟩ := hcov g
    refine ⟨Fin.castAdd b' j, ?_⟩
    have hM : M (Fin.castAdd b' j) = m₁ j := Fin.append_left _ _ _
    rw [hM, ← (J.cell_eq_iff U (hc j).2.1.carries (hm₁ j).2.1.carries).2 (hq₁ j)]
    exact hj
  have covF' : ∀ g, ∃ j, g ∈ J'.cell U' (M' j) := by
    intro g
    obtain ⟨j, hj⟩ := hcov' g
    refine ⟨Fin.natAdd b j, ?_⟩
    have hM : M' (Fin.natAdd b j) = m₂' j := Fin.append_right _ _ _
    rw [hM, ← (J'.cell_eq_iff U' (hd j).2.1.carries (hm₂' j).2.1.carries).2 (hq₂ j)]
    exact hj
  have hiff : ∀ j j', J.cell U (M j) = J.cell U (M j') ↔ J'.cell U' (M' j) = J'.cell U' (M' j') := by
    intro j j'
    rw [J.cell_eq_iff U (hE j).1.2.1.carries (hE j').1.2.1.carries,
      J'.cell_eq_iff U' (hE j).2.2.1.carries (hE j').2.2.1.carries]
    exact hC' (E j) (E j') (M j) (M j') (M' j) (M' j') (hE j).1 (hE j').1 (hE j).2 (hE j').2
  obtain ⟨b'', s, hs, hs'⟩ := exists_common_partition (fun j => J.cell U (M j))
    (fun j => J'.cell U' (M' j)) covF covF'
    (fun j j' _ h h' => J.cell_eq_of_mem_of_mem U h h')
    (fun j j' _ h h' => J'.cell_eq_of_mem_of_mem U' h h') hiff
  exact ⟨b'', fun j => E (s j), fun j => M (s j), fun j => M' (s j), fun j => (hE (s j)).1,
    fun j => (hE (s j)).2, hs, hs'⟩

end Langlands.Endoscopy.Weighted.Facet
