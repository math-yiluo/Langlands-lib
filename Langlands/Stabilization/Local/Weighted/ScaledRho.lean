import Langlands.Stabilization.Local.Weighted.RootScaling
import Langlands.Stabilization.Local.Weighted.ModifiedRho

/-! # Modified coefficients for a function on absolute roots -/

noncomputable section
open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted

/-- The Levi inclusion, root groups and pole tests for the ordinary
calculation in an auxiliary group with point group `H`. -/
structure SplitRhoModel (K : Type*) [NontriviallyNormedField K]
    (M H : Type*) [Group M] [Group H]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (T : Finset A) (V : T → Type*) [∀ γ, NormedAddCommGroup (V γ)]
    [∀ γ, NormedSpace K (V γ)] where
  incl : M →* H
  injective : Function.Injective incl
  U : A → Subgroup H
  tests : ∀ γ : T, RankOneTest K (multipleGroup incl.range T U γ.val) A (V γ)

/-- Ordinary split coefficients in a group containing a copy of `M`. -/
def SplitRhoModel.ordinary {K : Type*} [NontriviallyNormedField K]
    {M H : Type*} [Group M] [Group H]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {T : Finset A} {V : T → Type*} [∀ γ, NormedAddCommGroup (V γ)]
    [∀ γ, NormedSpace K (V γ)] (D : SplitRhoModel K M H T V) (u : M) : A → A :=
  modifiedRhoSplit D.incl.range T D.U D.tests (D.incl.rangeRestrict u)

/-- The members of `T` on the positive rational ray of `β`. -/
def rationalRay {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : Finset A) (β : A) : Finset A :=
  T.filter fun γ => ∃ q : ℚ, 0 < q ∧ γ = (q : ℝ) • β

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (B : E → ℚ) (a : Submodule ℝ E)

/-- The ordinary roots of the connected Levi centre in `G_β` of MW II.1.8(5). -/
def ordinaryRootsAt (β : a) : Finset a :=
  (restrictedRoots a (multipleRootsB R B a β)).erase 0

variable {K : Type*} [NontriviallyNormedField K] {M : Type*} [Group M]
  {H : restrictedB R B a → Type*} [∀ β, Group (H β)]
  {V : ∀ β : restrictedB R B a, ordinaryRootsAt R B a β.val → Type*}
  [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace K (V β γ)]
  (D : ∀ β : restrictedB R B a, SplitRhoModel K M (H β) (ordinaryRootsAt R B a β.val) (V β))
  (u : M)

/-- The first sum in II.1.8(6), calculated in the auxiliary group for `β`. -/
def scaledLeading (β : a) : a :=
  if h : β ∈ restrictedB R B a then
    ∑ γ ∈ rationalRay (ordinaryRootsAt R B a β) β, (D ⟨β, h⟩).ordinary u γ
  else 0

/-- The coefficients of II.1.8(6) on the connected centre over a splitting field. -/
def scaledRhoSplit : a → a :=
  splitRho (restrictedB R B a) (scaledLeading R B a D u)

/-- Descent to the split component `b` of the Levi centre. -/
def scaledRho (b : Submodule ℝ a) : b → b :=
  projectedRho b (restrictedB R B a) (scaledRhoSplit R B a D u)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.scaledRho
