import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormLie

/-! # Diagonal parabolic pairs for the classical matrix groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual
open Langlands.LinearLieGroup SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {N : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}

/-- A parabolic pair with an explicit diagonal regular element. Labels increase
along an upper flag, hence the minus sign. No monotonicity is required. -/
structure FlagPair (R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G)
    (lab : Fin N → ℤ) where
  pair : ParabolicPair R
  regular : pair.regular = Matrix.diagonal fun i => algebraMap ℝ K (-(lab i : ℝ))

def FormLie.flag (F : FormLie R) (lab : Fin N → ℤ) (hl : ∀ i, lab (F.p i) = -lab i) :
    FlagPair R lab where
  pair := (F.grading (fun i => -(lab i : ℝ)) (by intro i; rw [hl, Int.cast_neg])).pair
  regular := rfl

section BC

variable (b : SplitBC.Family) (n : ℕ) (L : Type*) [RCLike L]
  [IsModuleTopology ℝ (SplitBC.Mat b n L)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat b n L)).IsPositive)

def bcLie : FormLie (bcGroup b n L hp) :=
  FormLie.ofModel _ (bcModel b n L hp) (by unfold bcGroup; apply IsometryModel.realize_lie)
    rfl Fin.revPerm Fin.rev_rev (fun y => SplitBC.gramSign b n L y.rev)
    AlgEquiv.refl rfl (fun _ _ _ => rfl)

def bcFlag (lab : SplitBC.Index b n → ℤ) (hl : IsSelfDual lab) :
    FlagPair (bcGroup b n L hp) lab := (bcLie b n L hp).flag lab hl

def bcStandard (c : EvenOrthogonal.Cuts n) :
    FlagPair (bcGroup b n L hp) (SplitBC.cutLabel b c) :=
  bcFlag b n L hp _ (SplitBC.cutLabel_isSelfDual c)

end BC

theorem signedAnti_monomial (n : ℕ) : signedAntidiagonalUnit n ℂ =
    monomial Fin.revPerm (fun y => (-1 : ℂˣ) ^ y.rev.val) := by
  apply Units.ext
  ext i j
  change signedAntidiagonal n ℂ i j = _
  rw [monomial_apply]
  change (if j = i.rev then (-1 : ℂ) ^ i.val else 0) = if i = j.rev then _ else _
  by_cases h : i = j.rev
  · subst i
    simp
  · rw [ite_eq_right (fun e => h (by rw [e, Fin.rev_rev])), ite_eq_right h]

def unitaryLie (n : ℕ) : FormLie (unitaryReal n) :=
  FormLie.ofModel _ (unitaryModel n) rfl rfl Fin.revPerm Fin.rev_rev
    (fun y => (-1 : ℂˣ) ^ y.rev.val) Complex.conjAe (signedAnti_monomial n) (fun _ _ _ => rfl)

def unitaryFlag (lab : Fin N → ℤ) (hl : IsSelfDual lab) :
    FlagPair (unitaryReal N) lab := (unitaryLie N).flag lab hl

def unitaryStandard (b : SplitBC.Family) {n : ℕ} (c : EvenOrthogonal.Cuts n) :
    FlagPair (unitaryReal (SplitBC.size b n)) (SplitBC.cutLabel b c) :=
  unitaryFlag _ (SplitBC.cutLabel_isSelfDual c)

section Even

variable (m : ℕ) (split : Bool) (L : Type*) [RCLike L]
  [IsModuleTopology ℝ (evenMat m L)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m L)).IsPositive)

def evenPerm : Equiv.Perm (Coord m) := if split then Fin.revPerm else pairPerm m

theorem evenPerm_invol : Function.Involutive (evenPerm m split) := by
  cases split
  · intro i
    change pairPerm m (pairPerm m i) = i
    by_cases h : i = mid m
    · rw [h, pairPerm_mid, pairPerm_mid]
    by_cases h' : i = mid' m
    · rw [h', pairPerm_mid', pairPerm_mid']
    rw [pairPerm_of_ne h h', pairPerm_apply, Fin.rev_rev, Equiv.swap_apply_of_ne_of_ne h h']
  · exact Fin.rev_rev

def orthogonalLie : FormLie (evenModel m split L hp).full :=
  FormLie.ofModel _ (evenModel m split L hp) rfl rfl (evenPerm m split)
    (evenPerm_invol m split) 1 AlgEquiv.refl rfl (fun _ _ _ => rfl)

def specialLie : FormLie (specialGroup _ (evenModel m split L hp) rfl) :=
  FormLie.ofModel _ (evenModel m split L hp) (specialInclusion _ (evenModel m split L hp) rfl).lie_eq
    rfl (evenPerm m split) (evenPerm_invol m split) 1 AlgEquiv.refl rfl (fun _ _ _ => rfl)

def orthogonalFlag (lab : Coord m → ℤ) (hl : ∀ i, lab (evenPerm m split i) = -lab i) :
    FlagPair (evenModel m split L hp).full lab := (orthogonalLie m split L hp).flag lab hl

def specialFlag (lab : Coord m → ℤ) (hl : ∀ i, lab (evenPerm m split i) = -lab i) :
    FlagPair (specialGroup _ (evenModel m split L hp) rfl) lab :=
  (specialLie m split L hp).flag lab hl

theorem evenPerm_widen (c : EvenOrthogonal.Cuts m) (i : Coord m) :
    SplitBC.cutLabel .sp c.widen (evenPerm m split i) = -SplitBC.cutLabel .sp c.widen i := by
  cases split
  · exact pairPerm_label c i
  · exact SplitBC.cutLabel_isSelfDual c.widen i

theorem evenPerm_split (c : EvenOrthogonal.Cuts (m + 1)) (i : Coord m) :
    SplitBC.cutLabel .sp c (evenPerm m true i) = -SplitBC.cutLabel .sp c i :=
  SplitBC.cutLabel_isSelfDual c i

end Even

/-- Arbitrary ordered blocks for a full general linear group, also covering
split unitary groups in the first general linear coordinate. -/
def linearFlag (R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) (GeneralLinear N K))
    (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (lab : Fin N → ℤ) : FlagPair R lab where
  pair := SmoothModel.Grading.pair {
    elem := Matrix.diagonal fun i => algebraMap ℝ K (-(lab i : ℝ))
    lie := by
      rw [RealReductiveGroup.mem_lieAlgebra]
      intro t
      rw [hu]
      exact ⟨expUnit (Matrix (Fin N) (Fin N) K)
        (t • Matrix.diagonal fun i => algebraMap ℝ K (-(lab i : ℝ))), rfl⟩
    fixed := by
      rw [hd]
      change (Matrix.diagonal fun i => algebraMap ℝ K (-(lab i : ℝ)))ᴴ = _
      ext i j
      by_cases h : i = j <;> simp [h, Ne.symm, RCLike.algebraMap_eq_ofReal] }
  regular := rfl

def glRealFlag (lab : Fin N → ℤ) : FlagPair (glReal N) lab :=
  linearFlag _ rfl rfl lab

def glComplexFlag (lab : Fin N → ℤ) : FlagPair (glComplex N) lab :=
  linearFlag _ rfl rfl lab

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
