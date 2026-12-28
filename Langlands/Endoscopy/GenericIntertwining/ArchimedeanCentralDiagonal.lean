import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormEntries
import Langlands.Endoscopy.Classical.TitsEvenBasedProof

/-! # The integral split centre commutes with the level centralizer -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Shimura ClassicalTits ClassicalForm SmoothModel
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {κ : Kind} {n : ℕ} {L : Levi κ n} {y : Lattice n}
  {i j : Coord κ n}

theorem linear_exponent (x : Lattice n) (u : Fin n) : exponent .linear x u = x u :=
  exponent_left .linear x u

private theorem negative_exponent (x : Lattice n) (u : Coord κ n) :
    exponent κ (-x) u = -exponent κ x u := by
  unfold exponent
  split
  · rfl
  split
  · rfl
  · exact neg_zero.symm

/-- An ordered pair off the exceptional type D antidiagonal tests one positive coroot. -/
theorem pair_test (hij : i < j) (hd : κ = .even → i.rev ≠ j) :
    ∃ r ∈ positive κ n, ∀ x : Lattice n,
      0 < dotProduct r x ↔ exponent κ x j < exponent κ x i := by
  cases κ with
  | linear =>
    change Fin n at i j
    refine ⟨axis i - axis j, Coroot.positive_iff.mpr (Or.inl ⟨i, j, hij, rfl⟩), fun x => ?_⟩
    rw [linear_exponent x j, linear_exponent x i]
    simp [sub_dotProduct, axis]
  | odd => exact BC.Transporter.pair_coroot (b := .oddSO) (n := n) hij
  | symplectic => exact BC.Transporter.pair_coroot (b := .sp) (n := n) hij
  | even =>
    obtain ⟨r, hr, he⟩ := ClassicalTits.Even.BasedTransport.coroot_of_pair hij (hd rfl)
    exact ⟨r, hr, fun x => by rw [he, sub_pos]⟩

private theorem central_lt (hy : y ∈ L.splitCenter) (hij : i < j)
    (hd : κ = .even → i.rev ≠ j) (he : exponent κ L.level i = exponent κ L.level j) :
    exponent κ y i = exponent κ y j := by
  obtain ⟨r, hr, ht⟩ := pair_test hij hd
  have hz (x : Lattice n) : dotProduct r x = 0 ↔ exponent κ x i = exponent κ x j := by
    have h := ht x
    have hn := ht (-x)
    rw [dotProduct_neg, negative_exponent, negative_exponent] at hn
    omega
  exact (hz y).mp (hy.2 r (Finset.mem_filter.mpr ⟨hr, (hz _).mpr he⟩))

/-- Integral central cocharacters are constant on the level fibres, with
the opposite type D pair excluded. -/
theorem central_eq (hy : y ∈ L.splitCenter) (hd : κ = .even → i.rev ≠ j)
    (he : exponent κ L.level i = exponent κ L.level j) :
    exponent κ y i = exponent κ y j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact central_lt hy h hd he
  · rfl
  · exact (central_lt hy h (fun hk hji => hd hk (by rw [← hji, Fin.rev_rev])) he.symm).symm

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R}

/-- The matrix grading of a parabolic pair is the classical Levi level. -/
def AtLevel (L : Levi κ n) (S : ParabolicPair R) : Prop :=
  S.regular = splitMatrix κ K L.level

theorem AtLevel.of_flag {lab : Coord κ n → ℤ} (Q : FlagPair R lab)
    (hl : ∀ i, exponent κ L.level i = -lab i) : AtLevel L Q.pair := by
  rw [AtLevel, Q.regular, splitMatrix]
  simp only [hl, Int.cast_neg]

omit [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)] in
theorem commute_splitMatrix_iff (x : Lattice n) (X : Matrix (Coord κ n) (Coord κ n) K) :
    Commute (splitMatrix κ K x) X ↔
      ∀ i j, X i j ≠ 0 → exponent κ x i = exponent κ x j := by
  rw [splitMatrix, diagonal_commute_iff]
  simp only [(algebraMap ℝ K).injective.eq_iff, Int.cast_inj]

namespace AtLevel

/-- It suffices to check the real Lie and Cartan equations and the
exceptional opposite entries in type D. -/
theorem split (h : AtLevel L S)
    (hl : ∀ y ∈ L.splitCenter, splitMatrix κ K y ∈ R.lieAlgebra)
    (hf : ∀ y ∈ L.splitCenter, R.dagger (splitMatrix κ K y) = splitMatrix κ K y)
    (he : κ = .even → ∀ y ∈ L.splitCenter, ∀ i : Coord κ n,
      HasEntry R i i.rev → exponent κ y i = exponent κ y i.rev) : SplitMatrices L S := by
  intro y hy
  rw [Grading.mem_split_iff]
  refine ⟨hl y hy, hf y hy, fun X hx hc => ?_⟩
  rw [show S.regular = _ from h, commute_splitMatrix_iff] at hc
  rw [commute_splitMatrix_iff]
  intro i j hij
  by_cases hd : κ = .even → i.rev ≠ j
  · exact central_eq hy hd (hc i j hij)
  push Not at hd
  obtain ⟨hk, rfl⟩ := hd
  exact he hk y hy i ⟨X, hx, hij⟩

/-- For a symmetric form with unit coefficients a reflected pair cannot
support a nonzero entry. A fixed coordinate has zero exponent. -/
theorem of_form (h : AtLevel L S) (F : FormLie R)
    (hop : ∀ y ∈ L.splitCenter, ∀ i, exponent κ y (F.p i) = -exponent κ y i)
    (he : κ = .even → F.c = 1 ∧ F.σ = AlgEquiv.refl ∧ ∀ i, F.p i = i.rev ∨ F.p i = i) :
    SplitMatrices L S := by
  let D (y : Lattice n) (hy : y ∈ L.splitCenter) :=
    F.grading (fun i => (exponent κ y i : ℝ)) (fun i => by rw [hop y hy, Int.cast_neg])
  refine h.split (fun y hy => (D y hy).lie) (fun y hy => (D y hy).fixed) ?_
  intro hk y hy i hij
  obtain ⟨hc, hσ, hp⟩ := he hk
  rcases hp i with hi | hi
  · obtain ⟨X, hx, hn⟩ := hij
    have hr : F.p i.rev = i := by rw [← hi, F.invol]
    have hz := (F.mem X).mp hx i i.rev
    rw [hr, hi, hc, hσ] at hz
    simp only [Pi.one_apply, Units.val_one, mul_one, one_mul] at hz
    change X i i.rev + X i i.rev = 0 at hz
    rw [← two_mul] at hz
    exact (hn ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).elim
  · have hz := hop y hy i
    rw [hi] at hz
    subst κ
    rw [ClassicalTits.Even.BasedTransport.rev_exp]
    exact hz

end AtLevel

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
