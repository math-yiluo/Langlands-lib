import Langlands.Cohomology.ArtinComparison.BoundedCoveringLocalFreeness
import Langlands.Cohomology.ArtinComparison.ComplexSectionPoints
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Matrix.Mul

/-! # Proper GAGA for holomorphic frames and sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Matrix

namespace Langlands.Cohomology.ArtinComparison

/-- The holomorphic function on the complex points of an algebraic open given by a regular
function on that open. -/
def complexAnalytification (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens) :
    Γ(Y.left, U) →+* complexHolomorphicSections Y (complexZariskiOpen Y U) where
  toFun a := ⟨fun y => complexLocalValue Y U a y.1, fun y =>
    ⟨complexLocalValue Y U a, isComplexAnalyticAt_complexLocalValue a y.2,
      Filter.Eventually.of_forall fun _ _ => rfl⟩⟩
  map_one' := Subtype.ext (funext fun y => by
    change complexLocalValue Y U 1 y.1 = 1
    rw [← complexSectionEvaluate_apply y, map_one])
  map_mul' a b := Subtype.ext (funext fun y => by
    change complexLocalValue Y U (a * b) y.1 =
      complexLocalValue Y U a y.1 * complexLocalValue Y U b y.1
    rw [← complexSectionEvaluate_apply y, ← complexSectionEvaluate_apply y,
      ← complexSectionEvaluate_apply y, map_mul])
  map_zero' := Subtype.ext (funext fun y => by
    change complexLocalValue Y U 0 y.1 = 0
    rw [← complexSectionEvaluate_apply y, map_zero])
  map_add' a b := Subtype.ext (funext fun y => by
    change complexLocalValue Y U (a + b) y.1 =
      complexLocalValue Y U a y.1 + complexLocalValue Y U b y.1
    rw [← complexSectionEvaluate_apply y, ← complexSectionEvaluate_apply y,
      ← complexSectionEvaluate_apply y, map_add])

theorem complexAnalytification_apply (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens)
    (a : Γ(Y.left, U)) (y : complexZariskiOpen Y U) :
    (complexAnalytification Y U a).1 y = complexLocalValue Y U a y.1 :=
  rfl

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}

/-- A frame of a sheaf of algebras over the scalar holomorphic sheaf on an open set `V`: a finite
family of sections whose restrictions form a basis of the sections over every open subset of
`V`, with holomorphic coefficients. -/
def IsAnalyticAlgebraFrame (s : complexHolomorphicSheaf R ⟶ A) {V : Opens (complexPoints R)}
    {d : ℕ} (e : Fin d → A.presheaf.obj (op V)) : Prop :=
  ∀ (W : Opens (complexPoints R)) (i : W ⟶ V),
    Function.Bijective (analyticSectionLinearCombination s i e)

/-- An algebraic frame atlas of a sheaf of algebras over the scalar holomorphic sheaf: affine
opens of the scheme covering it, a frame of the algebra on the complex points of each of
them, and regular transition matrices. On the complex points of `opens a ⊓ opens b`, the
`k`-th section of the frame on `opens b` is the combination of the frame on `opens a` with
coefficients the holomorphic functions of the `k`-th column of `transition a b`. -/
structure AlgebraicFrameAtlas (s : complexHolomorphicSheaf R ⟶ A) where
  /-- The index type of the atlas. -/
  ι : Type
  /-- The affine opens of the atlas. -/
  opens : ι → R.left.Opens
  isAffineOpen : ∀ a, IsAffineOpen (opens a)
  iSup_opens : ⨆ a, opens a = ⊤
  /-- The number of sections of the frame on each open. -/
  rank : ι → ℕ
  /-- The frame on the complex points of each open. -/
  frame : ∀ a, Fin (rank a) → A.presheaf.obj (op (complexZariskiOpen R (opens a)))
  isFrame : ∀ a, IsAnalyticAlgebraFrame s (frame a)
  /-- The regular transition matrices. -/
  transition : ∀ a b, Matrix (Fin (rank a)) (Fin (rank b)) Γ(R.left, opens a ⊓ opens b)
  frame_eq : ∀ a b (k : Fin (rank b)),
    A.presheaf.map (homOfLE (complexZariskiOpen_mono R
        (inf_le_right : opens a ⊓ opens b ≤ opens b))).op (frame b k) =
      analyticSectionLinearCombination s
        (homOfLE (complexZariskiOpen_mono R (inf_le_left : opens a ⊓ opens b ≤ opens a)))
        (frame a) (fun l => complexAnalytification R (opens a ⊓ opens b) (transition a b l k))

/-- **Holomorphic vector bundles are algebraic** (essential surjectivity in proper GAGA, for
locally free sheaves). On the complex points of a smooth proper complex scheme, every sheaf of
algebras over the scalar holomorphic sheaf which is finite locally free as a module has an
algebraic frame atlas. -/
def ProperAnalyticAlgebraFrameAtlasStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom]
    (A : (complexPoints R).Sheaf CommRingCat) (s : complexHolomorphicSheaf R ⟶ A),
    IsFiniteLocallyFreeAnalyticAlgebra s → Nonempty (AlgebraicFrameAtlas s)

/-- The restriction of a matrix of regular functions on `U` to a smaller open `V`. -/
def regularMatrixRestrict {X : Scheme} {U V : X.Opens} (h : V ≤ U) {m n : Type}
    (M : Matrix m n Γ(X, U)) : Matrix m n Γ(X, V) :=
  M.map (X.presheaf.map (homOfLE h).op).hom

/-- Matrices `g a b` of regular functions on `U a ⊓ U b` form a cocycle: `g a a = 1`, and
`g a b * g b c = g a c` after restriction to `U a ⊓ U b ⊓ U c`. -/
def IsRegularMatrixCocycle {X : Scheme} {ι : Type} (U : ι → X.Opens) {κ : ι → Type}
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b)) : Prop :=
  (∀ a, g a a = 1) ∧
    ∀ a b c,
      regularMatrixRestrict (inf_le_left : U a ⊓ U b ⊓ U c ≤ U a ⊓ U b) (g a b) *
          regularMatrixRestrict
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U a ⊓ U b ⊓ U c ≤ U b ⊓ U c)
            (g b c) =
        regularMatrixRestrict
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U a ⊓ U b ⊓ U c ≤ U a ⊓ U c)
          (g a c)

/-- Families `v a` of holomorphic functions on the complex points of `U a` are compatible with
matrices `g a b` of regular functions on `U a ⊓ U b`: on the complex points of `U a ⊓ U b`,
`v a` is the product of the analytification of `g a b` with `v b`. -/
def IsHolomorphicCocycleSection (R : Over (Spec (.of ℂ))) {ι : Type} (U : ι → R.left.Opens)
    {κ : ι → Type} [∀ a, Fintype (κ a)] (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b))
    (v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a))) : Prop :=
  ∀ a b, (fun k => complexHolomorphicRestrict
      (homOfLE (complexZariskiOpen_mono R (inf_le_left : U a ⊓ U b ≤ U a))) (v a k)) =
    (g a b).map (complexAnalytification R (U a ⊓ U b)) *ᵥ (fun k =>
      complexHolomorphicRestrict
        (homOfLE (complexZariskiOpen_mono R (inf_le_right : U a ⊓ U b ≤ U b))) (v b k))

/-- **Holomorphic sections of algebraic vector bundles are algebraic** (the comparison of global
sections in proper GAGA, for locally free sheaves). Let a smooth proper complex scheme be covered
by Zariski opens `U a`, and let `g a b` be regular matrices on `U a ⊓ U b` forming a cocycle.
Every family of holomorphic coordinate vectors `v a` on the complex points of `U a` with
`v a = g a b * v b` on the complex points of `U a ⊓ U b` consists of regular functions. -/
def ProperAlgebraicCocycleSectionsStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom] (ι : Type)
    (U : ι → R.left.Opens), ⨆ a, U a = ⊤ →
    ∀ (κ : ι → Type) [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
      (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)), IsRegularMatrixCocycle U g →
      ∀ v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a)),
        IsHolomorphicCocycleSection R U g v →
        ∃ w : ∀ a, κ a → Γ(R.left, U a), ∀ a k, complexAnalytification R (U a) (w a k) = v a k

end Langlands.Cohomology.ArtinComparison
