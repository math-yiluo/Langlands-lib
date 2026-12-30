import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedPath

/-! # Reading every root direction from a classical weight -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Shimura ClassicalTits ClassicalWeight LiftScalar ClassicalForm
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {κ : Kind} {L : Levi κ n}

private def entryExponent (i : Coord κ n) : Lattice n →+ ℤ where
  toFun x := exponent κ x i
  map_zero' := by unfold exponent; split_ifs <;> simp
  map_add' x y := by unfold exponent; split_ifs <;> simp [add_comm]

private theorem proportional (f : Lattice n →+ ℤ) (r l y : Lattice n)
    (hs : ∀ x, 0 < dotProduct r x ↔ 0 < f x) :
    dotProduct r l * f y = dotProduct r y * f l := by
  let z := dotProduct r l • y - dotProduct r y • l
  have hz : dotProduct r z = 0 := by
    unfold z
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have he : f z = 0 := by
    have h₁ := hs z
    have h₂ := hs (-z)
    rw [dotProduct_neg, map_neg] at h₂
    omega
  simpa only [z, map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] using he

private theorem ordered_entry (hL : L.Standard) {i j : Coord κ n}
    (hd : κ = .even → i.rev ≠ j)
    (hp : 0 < (entryExponent i - entryExponent j) L.level) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst j
    simp at hp
  obtain ⟨r, hr, ht⟩ := pair_test h (fun hk he => hd hk (by rw [← he, Fin.rev_rev]))
  have hn : 0 < dotProduct r (-L.level) := by
    apply (ht _).mpr
    change entryExponent i (-L.level) < entryExponent j (-L.level)
    rw [map_neg, map_neg, neg_lt_neg_iff]
    exact sub_pos.mp hp
  rw [dotProduct_neg, neg_pos] at hn
  exact ((hL.1 r hr).not_gt hn).elim

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R}

namespace RootModel

/-- In type D, an occupied antidiagonal entry has level difference zero. -/
def EvenEntries (L : Levi κ n) (R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G) : Prop :=
  κ = .even → ∀ i : Coord κ n, HasEntry R i i.rev →
    exponent κ L.level i = exponent κ L.level i.rev

theorem antidiagonal (F : FormLie R) (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl)
    (hp : ∀ i, F.p i = i.rev ∨ F.p i = i)
    (hop : ∀ i, exponent κ L.level (F.p i) = -exponent κ L.level i)
    (hk : κ = .even) (i : Coord κ n) (hij : HasEntry R i i.rev) :
    exponent κ L.level i = exponent κ L.level i.rev := by
  rcases hp i with hi | hi
  · obtain ⟨X, hx, hn⟩ := hij
    have hr : F.p i.rev = i := by rw [← hi, F.invol]
    have hz := (F.mem X).mp hx i i.rev
    rw [hr, hi, hc, hσ] at hz
    simp only [Pi.one_apply, Units.val_one, mul_one, one_mul] at hz
    change X i i.rev + X i i.rev = 0 at hz
    rw [← two_mul] at hz
    exact (hn ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).elim
  · have hz := hop i
    rw [hi] at hz
    subst κ
    rw [ClassicalTits.Even.BasedTransport.rev_exp]
    exact hz

variable (J : RootModel L S) (hL : L.Standard) (hs : SplitShape L S)
  (hd : RootModel.EvenEntries L R)

include J in
private theorem root_entry {γ : Module.Dual ℝ S.splitPart} (hg : S.IsRoot γ) :
    ∃ i j : Coord κ n, HasEntry R i j ∧ ∀ y ∈ L.splitCenter,
      γ (J.matrices.eval y) = (((entryExponent i - entryExponent j) y : ℤ) : ℝ) := by
  obtain ⟨X, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg.2
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! hc
    exact hn (Matrix.ext hc)
  refine ⟨i, j, ⟨X, (S.mem_rootSpace.mp hx).1, hij⟩, ?_⟩
  intro y hy
  have he := congrArg (fun M : Matrix (Coord κ n) (Coord κ n) K => M i j)
    ((S.mem_rootSpace.mp hx).2 (J.matrices.eval y))
  rw [J.matrices.coe_eval hy, splitMatrix, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def, mul_comm (X i j), ← sub_mul] at he
  change γ (J.matrices.eval y) = ((exponent κ y i - exponent κ y j : ℤ) : ℝ)
  rw [Int.cast_sub]
  apply (algebraMap ℝ K).injective
  rw [map_sub]
  exact (mul_right_cancel₀ hij he).symm

include hL hs hd in
theorem positive_direction {δ : Module.Dual ℝ S.splitPart}
    (hδ : δ ∈ (labeling S).pos (baseLabel S)) :
    ∃ r ∈ positive κ n, restrict L r ∈ positiveWeights L ∧
      S.rootRay (J.readsRoots.root (restrict L r)) = δ := by
  have hp : 0 < δ S.regularElement := hδ.2
  obtain ⟨γ, hg, rfl⟩ := hδ.1
  obtain ⟨i, j, hij, he⟩ := J.root_entry hg
  let f := entryExponent i - entryExponent j
  have hm := level_mem hL
  have hf : 0 < f L.level := by
    rw [S.rootRay_pos hg, J.regular hL, he _ hm] at hp
    exact Int.cast_pos.mp hp
  have hn : κ = .even → i.rev ≠ j := by
    rintro hk rfl
    change 0 < exponent κ L.level i - exponent κ L.level i.rev at hf
    rw [hd hk i hij, sub_self] at hf
    exact lt_irrefl _ hf
  obtain ⟨r, hr, ht⟩ := pair_test (ordered_entry hL hn hf) hn
  have htest : ∀ y, 0 < dotProduct r y ↔ 0 < f y :=
    fun y => (ht y).trans sub_pos.symm
  have hrp := (htest _).mpr hf
  have hβ : restrict L r ∈ positiveWeights L := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
    intro hz
    have hv := restrict_eval r L.level hm
    rw [hz, Pi.zero_apply] at hv
    exact hrp.ne hv
  refine ⟨r, hr, hβ, ?_⟩
  obtain ⟨_, c, hc, hc'⟩ := J.readsRoots.root_spec hL (Finset.mem_union_left _ hβ)
  refine LinearMap.ext_on_range (v := fun y : L.splitCenter => J.matrices.eval y.val)
    (J.spans hs) ?_
  intro y
  have hx : ((dotProduct r L.level : ℤ) : ℝ) * (f y.val : ℝ) =
      ((dotProduct r y.val : ℤ) : ℝ) * (f L.level : ℝ) := by
    exact_mod_cast proportional f r L.level y.val htest
  have hr' : 0 < ((dotProduct r L.level : ℤ) : ℝ) := by exact_mod_cast hrp
  have hf' : 0 < (f L.level : ℝ) := by exact_mod_cast hf
  simp only [ParabolicPair.rootRay, LinearMap.smul_apply, smul_eq_mul, J.regular hL,
    hc' L.level hm, hc' y.val y.property, restrict_eval r L.level hm,
    restrict_eval r y.val y.property, he L.level hm, he y.val y.property]
  change |c * ((dotProduct r L.level : ℤ) : ℝ)|⁻¹ * (c * ((dotProduct r y.val : ℤ) : ℝ)) =
    |(f L.level : ℝ)|⁻¹ * (f y.val : ℝ)
  rw [abs_of_pos (mul_pos hc hr'), abs_of_pos hf']
  field_simp
  nlinarith [hx]

end RootModel

namespace PinnedPath

variable {E : Type*} [RCLike E] {U V : ParabolicPair R}
  {M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q) (e : ℝˣ)

theorem grading_onto
    (hd : RootModel.EvenEntries L R)
    {δ : Module.Dual ℝ S.splitPart} (hδ : δ ∈ S.rootDirections.roots) :
    ∃ r ∈ positive κ n, restrict L r ∈ H.P.P₁ ∧
      ((Z.grading H e).weights.dir (restrict L r) = δ ∨
        -(Z.grading H e).weights.dir (restrict L r) = δ) := by
  rw [H.weights.first]
  by_cases hp : δ ∈ (labeling S).pos (baseLabel S)
  · obtain ⟨r, hr, hβ, he⟩ := Z.root.positive_direction Z.hL Z.shape hd hp
    exact ⟨r, hr, hβ, Or.inl he⟩
  · have hn := (((labeling S).chamber (baseLabel S)).neg_mem hδ).mpr hp
    obtain ⟨r, hr, hβ, he⟩ := Z.root.positive_direction Z.hL Z.shape hd hn
    exact ⟨r, hr, hβ, Or.inr ((congrArg Neg.neg he).trans (neg_neg δ))⟩

end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
