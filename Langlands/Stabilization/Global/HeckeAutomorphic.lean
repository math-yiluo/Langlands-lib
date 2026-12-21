import Langlands.Stabilization.Global.HeckeClass

/-! # Automorphic occurrence of a family of Hecke eigenvalues -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- The realization of the automorphic forms of the connected group. -/
structure AutomorphicModel (D : HeckeData F G) where
  reductive : Langlands.GroupScheme.IsConnectedReductive G
  maximal : Langlands.CompactIwasawa.IsMaximalCompact D.K
  N : ℕ
  pos : 0 < N
  ρ : Langlands.GroupScheme.MatrixRepresentation G (Fin N)
  faithful : Langlands.GroupScheme.IsClosedSubgroup ρ
  d : ℕ
  smooth : SmoothOfRelativeDimension d G.X.hom
  commutator : AdelicDifferentialCommutator F G smooth

local notation "V₀" => FinitePlotSmoothRationalFunctions F G
local notation "act" => finitePlotSmoothRightAction F G

variable {D : HeckeData F G}

/-- Invariance for the finite adelic group, the maximal compact at infinity
and the enveloping algebra at infinity. -/
def AutomorphicModel.Invariant (M : AutomorphicModel D) (V : Submodule ℂ V₀) : Prop :=
  (∀ g, ∀ f ∈ V, finitePlotSmoothFiniteRightAction F G g f ∈ V) ∧
  (∀ k, ∀ f ∈ V, finitePlotSmoothInfiniteSubgroupAction F G D.K k f ∈ V) ∧
  (∀ a, ∀ f ∈ V, adelicEnvelopingAction F G M.smooth M.commutator a f ∈ V)

/-- A simple subquotient `V/W` of the automorphic forms, specified by its interval. -/
def AutomorphicModel.IsConstituent (M : AutomorphicModel D) (V W : Submodule ℂ V₀) : Prop :=
  V ≤ (adelicAutomorphicSubrepresentation F G D.K M.ρ M.smooth M.commutator
    M.reductive M.faithful M.maximal M.pos).toSubmodule ∧
  W < V ∧ M.Invariant V ∧ M.Invariant W ∧
  ∀ Y : Submodule ℂ V₀, W ≤ Y → Y ≤ V → M.Invariant Y → Y = W ∨ Y = V

namespace HeckeSpectrum
variable {U : HeckeSpectrum F G} {S : Finset (FinitePlace F)}

local instance formAddCommGroup : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The vector represented by `f` is spherical outside `S` modulo `W`. -/
def FixedMod (U : HeckeSpectrum F G) (S : Finset (FinitePlace F))
    (W : Submodule ℂ V₀) (f : V₀) : Prop :=
  ∀ k ∈ CanonicalSelectedTrace.outside (G := G) U.K S, act k f - f ∈ W

/-- Simultaneous spherical vectors exist in `V/W`. At each good place the
local double coset sums act on all vectors spherical at that place. -/
def Family.OccursIn (c : U.Family S) (V W : Submodule ℂ V₀) : Prop :=
  (∃ f ∈ V, f ∉ W ∧ U.FixedMod S W f) ∧
  ∀ v, ∀ hv : v ∉ S, ∀ f ∈ V,
    (∀ k ∈ U.K v, act (atOnePlace F G v k) f - f ∈ W) → ∀ g s,
    IsDoubleCosetTransversal (U.K v).toSubgroup g s →
    (∑ x ∈ s, act (atOnePlace F G v x) f) - U.eval v (c.value v hv) g • f ∈ W

/-- Automorphy of an untwisted family at a specified level. -/
def Family.Automorphic (c : U.Family S) (M : AutomorphicModel D) : Prop :=
  ∃ V W, M.IsConstituent V W ∧ c.OccursIn V W

/-- The automorphic labels for a triplet with the designated central datum. -/
def CAutAt (U : HeckeSpectrum F G) (M : AutomorphicModel D) (S : Finset (FinitePlace F)) :
    Set (U.Family S) :=
  {c | c ∈ U.CAAt D S ∧ c.Automorphic M ∧ c.Twisted}

/-- Forgetting finitely many coordinates of automorphic labels. -/
def CAut (U : HeckeSpectrum F G) (M : AutomorphicModel D) : Set U.HeckeClass :=
  {a | ∃ S, ∃ c : U.Family S, c ∈ U.CAutAt M S ∧ c.toClass = a}

end HeckeSpectrum
end Langlands.Stabilization.Global
