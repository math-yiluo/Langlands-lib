import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCentralSlices

/-! # Real split diagonals and descent for the classical forms -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup ClassicalTits ClassicalForm
open EvenOrthogonal.MatrixModel (mid mid' rev_mid rev_mid' pairPerm_mid pairPerm_mid' pairPerm_of_ne)
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] linearTopology oddTopology symplecticTopology evenTopology

variable {n : ℕ} {κ : Kind} {K : Type*} [RCLike K]

section General

variable [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} {L : Levi κ n}

local notation "Mat" => Matrix (Coord κ n) (Coord κ n) K

/-- The given pair with the negative level exponents as flag labels. -/
def AtLevel.flag (h : AtLevel L S) : FlagPair R (fun i => -exponent κ L.level i) where
  pair := S
  regular := by
    rw [show S.regular = _ from h, splitMatrix]
    simp only [Int.cast_neg, neg_neg]

namespace RootModel.SplitShape

private theorem real_diag (hd : R.dagger = AlgebraInvolution.ofStar) (X : S.splitPart)
    (hx : Matrix.IsDiag (X : Mat)) :
    ∃ d : Coord κ n → ℝ, (X : Mat) = Matrix.diagonal fun i => algebraMap ℝ K (d i) := by
  refine ⟨fun i => RCLike.re ((X : Mat) i i), ?_⟩
  have hs := S.dagger_eq _ X.property
  rw [hd] at hs
  change (X : Mat)ᴴ = (X : Mat) at hs
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, RCLike.algebraMap_eq_ofReal]
    symm
    apply RCLike.conj_eq_iff_re.mp
    exact congrArg (fun Z : Mat => Z i i) hs
  · rw [Matrix.diagonal_apply_ne _ hij, hx hij]

theorem form_diag (h : AtLevel L S) (F : FormLie R) (hf : F.FixedAxes) (X : S.splitPart) :
    ∃ d : Coord κ n → ℝ, (X : Mat) = Matrix.diagonal (fun i => algebraMap ℝ K (d i)) ∧
      ∀ i, d (F.p i) = -d i := by
  obtain ⟨d, hd⟩ := real_diag F.dagger X (F.split_diagonal h.flag hf X.property)
  refine ⟨d, hd, fun i => ?_⟩
  have he := (F.mem _).mp (S.splitPart_le X.property) i i
  rw [hd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, AlgEquiv.commutes,
    mul_comm _ (F.c i : K), ← mul_add] at he
  apply (algebraMap ℝ K).injective
  rw [map_neg, eq_neg_iff_add_eq_zero]
  exact (mul_eq_zero.mp he).resolve_left (F.c i).ne_zero

private theorem rev_axes (F : FormLie R) (hp : F.p = Fin.revPerm) : F.FixedAxes := by
  intro i j hij hi hj
  rw [hp] at hi hj
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  change i.rev.val = i.val at hi'
  change j.rev.val = j.val at hj'
  rw [Fin.val_rev] at hi' hj'
  exact (hij (Fin.ext (by omega))).elim

theorem reflected (h : AtLevel L S) (F : FormLie R) (hp : F.p = Fin.revPerm)
    (hg : ∀ y, L.galois.act y = y) : RootModel.SplitShape L S := by
  intro X
  obtain ⟨d, hd, he⟩ := form_diag h F (rev_axes F hp) X
  rw [hp] at he
  exact ⟨d, hd, fun _ => he, fun _ => hg _⟩

end RootModel.SplitShape
end General

namespace RootModel.SplitShape

theorem linear [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
    {A : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
    (hu : A.toUnits = MonoidHom.id _) (hd : A.dagger = AlgebraInvolution.ofStar)
    {S : ParabolicPair A} {L : Levi .linear n} (h : AtLevel L S)
    (hg : ∀ y, L.galois.act y = y) : RootModel.SplitShape L S := by
  have hall (X : Matrix (Fin n) (Fin n) K) : X ∈ A.lieAlgebra := by
    rw [RealReductiveGroup.mem_lieAlgebra]
    intro t
    rw [hu]
    exact ⟨expUnit _ (t • X), rfl⟩
  intro X
  have hx := (h.flag.scalar_of_full_lie hall _ X.property).1
  obtain ⟨d, he⟩ := real_diag (κ := .linear) (n := n) hd X hx
  exact ⟨d, he, fun hn => (hn rfl).elim, fun _ => hg _⟩

theorem unitary {S : ParabolicPair (unitaryReal n)} {L : Levi .linear n}
    (hg : L.galois = ClassicalTits.Unitary.descent n) (h : AtLevel L S) :
    RootModel.SplitShape L S := by
  intro X
  let F := unitaryLie n
  obtain ⟨d, hd, he⟩ := form_diag h F (rev_axes (κ := .linear) (n := n) F rfl) X
  refine ⟨d, hd, fun hn => (hn rfl).elim, fun t => ?_⟩
  ext i
  rw [hg]
  change -signedSlice t (d (F.p i)) = signedSlice t (d i)
  exact (congrArg (fun u => -signedSlice t u) (he i)).trans (by rw [signedSlice_neg, neg_neg])

open SplitBC (Mat)

theorem odd [IsModuleTopology ℝ (Mat .oddSO n K)]
    {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .oddSO n K)).IsPositive}
    {S : ParabolicPair (bcGroup .oddSO n K hp)} {L : Levi .odd n}
    (h : AtLevel L S) (hg : ∀ y, L.galois.act y = y) : RootModel.SplitShape L S :=
  reflected h (bcLie .oddSO n K hp) rfl hg

theorem symplectic [IsModuleTopology ℝ (Mat .sp n K)]
    {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .sp n K)).IsPositive}
    {S : ParabolicPair (bcGroup .sp n K hp)} {L : Levi .symplectic n}
    (h : AtLevel L S) (hg : ∀ y, L.galois.act y = y) : RootModel.SplitShape L S :=
  reflected h (bcLie .sp n K hp) rfl hg

section Even

variable {m : ℕ} {s : Bool} {L : Levi .even (m + 1)}
  [IsModuleTopology ℝ (evenMat m K)]

private theorem even_shape
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (evenMat m K) G} {S : ParabolicPair R}
    (h : AtLevel L S) (F : FormLie R) (hp : F.p = evenPerm m s)
    (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl)
    (hr : s = false → ∀ a : K, star a = a)
    (hs : s = true → ∀ y, L.galois.act y = y)
    (hg : s = false → L.galois = swapLast (m + 1)) : RootModel.SplitShape L S := by
  cases s
  · have hf : F.FixedAxes := by
      intro i j _ _ _ a
      simp [hσ, hc, hr rfl]
    intro X
    obtain ⟨d, hd, he⟩ := form_diag h F hf X
    rw [hp] at he
    change ∀ i, d (EvenOrthogonal.MatrixModel.pairPerm m i) = -d i at he
    have hz : d (mid m) = 0 := by
      have h₀ := he (mid m)
      rw [pairPerm_mid] at h₀
      linarith
    have hz' : d (mid' m) = 0 := by
      have h₀ := he (mid' m)
      rw [pairPerm_mid'] at h₀
      linarith
    refine ⟨d, hd, fun _ i => ?_, fun t => ?_⟩
    · change EvenOrthogonal.MatrixModel.Coord m at i
      change d i.rev = -d i
      by_cases hi : i = mid m
      · rw [hi, rev_mid, hz, hz', neg_zero]
      by_cases hj : i = mid' m
      · rw [hj, rev_mid', hz, hz', neg_zero]
      rw [← pairPerm_of_ne hi hj, he]
    · ext i
      rw [hg rfl]
      by_cases hi : i.val + 1 = m + 1
      · have hm : left .even i = mid m := Fin.ext (Nat.succ.inj hi)
        simp [swapLast, Signed.act, sliceVector, hm, hz, signedSlice]
      · have hi' : i.val ≠ m := fun he => hi (congrArg Nat.succ he)
        simp [swapLast, Signed.act, hi']
  · exact reflected h F hp (hs rfl)

variable {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive}
  (hr : s = false → ∀ a : K, star a = a)
  (hs : s = true → ∀ y, L.galois.act y = y)
  (hg : s = false → L.galois = swapLast (m + 1))

include hr hs hg

theorem orthogonal {S : ParabolicPair (evenModel m s K hp).full} (h : AtLevel L S) :
    RootModel.SplitShape L S :=
  even_shape h (orthogonalLie m s K hp) rfl rfl rfl hr hs hg

theorem special {S : ParabolicPair (specialGroup _ (evenModel m s K hp) rfl)} (h : AtLevel L S) :
    RootModel.SplitShape L S :=
  even_shape h (specialLie m s K hp) rfl rfl rfl hr hs hg

end Even

end RootModel.SplitShape
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
