import Langlands.Stabilization.Global.HeckeBlocks
import Langlands.Stabilization.Global.HeckePartition
import Langlands.Stabilization.Global.HeckeSplit

/-! # Induction on the standard degree in the preliminary comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u v w

/-- One simple group, with its embedding in the ambient group of degree `n`.
The embedding is part of the index even when the underlying group is fixed. -/
structure HeckeSimple (F : Type) [Field F] [NumberField F]
    (K : Type) [Field K] [NumberField K] [Algebra F K] (A : CuspidalData.{u}) (n : ℕ) where
  Z : HeckeStage F
  P : HeckeParameter Z K A n
  X : HeckeStage F
  [affine : IsAffineHom X.G.X.hom]
  [finiteType : LocallyOfFiniteType X.G.X.hom]
  D : HeckeDiscrete X
  T : HeckeTransfer X.U X.D Z.U Z.D
  σ : HeckeData.Symmetries F X.G
  invariant : ℝ → X.U.ClassParts X.D
  stable : ℝ → X.U.ClassParts X.D

attribute [instance] HeckeSimple.affine HeckeSimple.finiteType

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {n N : ℕ} {Z : HeckeStage F}

namespace HeckeSimple
variable (G : HeckeSimple F K A n)

/-- Vanishing of the two distributions on symmetric tests outside the image. -/
def Supported : Prop :=
  ∀ t, 0 ≤ t → ∀ c, ¬ G.P.Occurs t c → ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
    G.X.component G.T.transfer.val (G.invariant t) c f = 0 ∧
    G.X.component G.T.transfer.val (G.stable t) c f = 0

/-- The corresponding support property of the discrete spectrum. -/
def Exhaustive : Prop :=
  ∀ t, 0 ≤ t → ∀ c, ¬ G.P.Occurs t c → G.D.parts G.T.transfer.val t c = ∅

end HeckeSimple

/-- The family of simple data in each degree. -/
abbrev HeckeRanks (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K]
    [Algebra F K] (A : CuspidalData.{u}) := ∀ n, Set (HeckeSimple F K A n)

/-- The two conclusions used inductively, only for strictly smaller standard degree. -/
def HeckeRanks.Below (R : HeckeRanks F K A) (N : ℕ) : Prop :=
  ∀ n, n < N → ∀ G ∈ R n, G.Supported ∧ G.Exhaustive

/-- Effect of a change of embedding on the cuspidal labels. A twist by
an appropriate self-dual character is the intended application. -/
structure HeckeRelabel (A : CuspidalData.{u}) where
  map : ∀ m, A.Class m ≃ A.Class m
  duality : ∀ m π, map m (A.dual m π) = A.dual m (map m π)

def HeckeRelabel.act (τ : HeckeRelabel A) (s : FormalSum A.Class) : FormalSum A.Class :=
  s.map fun b => ⟨b.m, τ.map b.m b.label, b.n⟩

/-- A lower-degree label and the twist for its place in a direct sum. -/
structure HeckeLower (R : HeckeRanks F K A) (N : ℕ) where
  n : ℕ
  lt : n < N
  G : HeckeSimple F K A n
  mem : G ∈ R n
  t : ℝ
  nonneg : 0 ≤ t
  c : G.Z.U.CA G.Z.D
  τ : HeckeRelabel A

namespace HeckeLower
variable {R : HeckeRanks F K A} (L : HeckeLower R N)

def Stable : Prop :=
  ∃ f : L.G.X.D.space, f.val ∈ L.G.X.D.symmetric L.G.σ ∧
    L.G.X.component L.G.T.transfer.val (L.G.stable L.t) L.c f ≠ 0

def Discrete : Prop := (L.G.D.parts L.G.T.transfer.val L.t L.c).Nonempty

/-- All possible transported lower parameters, before invoking induction. -/
def summands : Set (FormalSum A.Class) :=
  {s | ∃ ψ, L.G.P.t ψ = L.t ∧ L.G.P.c ψ = L.c ∧ L.τ.act ψ.val.val = s}

end HeckeLower

namespace HeckeParameter
variable (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (t : ℝ) (c : Z.U.CA Z.D)

/-- A pair of nonzero stable factors with the standard direct-sum formulas
for any parameters realizing their respective labels. -/
def ProductSource : Prop :=
  ∃ L M : HeckeLower R N, L.n + M.n = N ∧ L.Stable ∧ M.Stable ∧
    ∀ s ∈ L.summands, ∀ r ∈ M.summands,
      P.Reads t c (fun j => P.arch s j + P.arch r j) (fun w => P.poly s w * P.poly r w)

/-- The GL part of a proper Levi has a positive-degree parameter. The
residual group is absent or contributes a lower discrete-spectrum label. -/
def LeviSource : Prop :=
  ∃ s : FormalSum A.Class, 0 < GlobalGL.degree s ∧
    let compatible := fun r =>
      P.Reads t c (fun j => P.arch s j + P.arch (dual A s) j + P.arch r j)
        (fun w => P.poly s w * P.poly (dual A s) w * P.poly r w)
    (2 * GlobalGL.degree s = N ∧ compatible 0) ∨
    ∃ L : HeckeLower R N, 2 * GlobalGL.degree s + L.n = N ∧ L.Discrete ∧
      ∀ r ∈ L.summands, compatible r

end HeckeParameter

/-- Factorization input for the inducing spaces attached to the proper regular classes. -/
def HeckeLevi.Sources {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type w} (H : HeckeLevi X V κ) (P : HeckeParameter Z K A N) (R : HeckeRanks F K A)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (t : ℝ) (c : Z.U.CA Z.D) : Prop :=
  ∀ a ∈ J.fibre (q ∘ classOf) t c, ∀ j : H.family.Pair,
    ((selected (J.label a) X.U.K S H.B (H.terms S)).selected j.1).Nonempty → P.LeviSource R t c

/-- Lower-degree support supplies the parameters of the factors. At a bad
label this excludes the proper product and empties every proper selection. -/
def HeckeInductionStatement : Prop :=
  HeckeBlocksStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A), R.Below N → P.Separates →
    (∀ L : HeckeLower R N, L.Stable ∨ L.Discrete →
      L.summands.Nonempty ∧ ∀ s ∈ L.summands, degree s = L.n ∧ SelfDual A s) ∧
    ∀ t c,
      (P.ProductSource R t c → ∃ s r, P.ProductBlocks t c s r) ∧
      (P.LeviSource R t c → ∃ s r, P.LeviBlocks t c s r) ∧
      (¬ P.Occurs t c → ¬ P.ProductSource R t c ∧ ¬ P.LeviSource R t c ∧
        ∀ {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
          {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
          {κ : Type w} (H : HeckeLevi X V κ) {S : Finset (FinitePlace F)} (J : HeckeJoint X S)
          (q : ↥(X.U.CA X.D) → Z.U.CA Z.D),
          H.Sources P R J q t c → H.EmptyProper J (J.fibre (q ∘ classOf) t c))

end Langlands.Stabilization.Global
