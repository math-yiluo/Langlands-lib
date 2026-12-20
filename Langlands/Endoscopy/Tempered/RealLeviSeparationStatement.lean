import Langlands.Representation.RealReductive.GlobalCharacterSeparation
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # Real characters on invariant Hecke tests -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.RealReductive Langlands.Archimedean
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe a g h c j d

/-- The test involution can be the identity. In the even special orthogonal case
use the action on the special orthogonal group by an outer representative. -/
structure RealPlace where
  A : Type a
  [ring : Ring A]
  [alg : Algebra ℝ A]
  [fd : FiniteDimensional ℝ A]
  [topA : TopologicalSpace A]
  [modtop : IsModuleTopology ℝ A]
  G : Type g
  [group : Group G]
  [topG : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  R : RealReductiveGroup A G
  μ : Measure G
  [haar : μ.IsHaarMeasure]
  θ : MulAut G
  square : Function.Involutive θ
  preserves : MeasurePreserving θ μ μ
  stable : ∀ f : R.biKFiniteTestFunctions, f.val ∘ θ ∈ R.biKFiniteTestFunctions

attribute [instance] RealPlace.ring RealPlace.alg RealPlace.fd RealPlace.topA RealPlace.modtop
  RealPlace.group RealPlace.topG RealPlace.topGroup RealPlace.meas RealPlace.borel RealPlace.haar

namespace RealPlace
open private globalIntegratedOperator from Langlands.Representation.RealReductive.GlobalCharacterProof

variable (D : RealPlace.{a,g})

/-- Integrated action for the specified Haar measure. -/
def act (π : HilbertRepresentation D.G) := globalIntegratedOperator D.R π D.μ

abbrev Raw := ↥D.R.biKFiniteTestFunctions

def full (f : D.Raw) : GlobalTestFunction D.R := ⟨f.val, f.property.1⟩

def twist (f : D.Raw) : D.Raw := ⟨f.val ∘ D.θ, D.stable f⟩

/-- The fixed subspace of smooth compactly supported bi-`K`-finite tests. -/
def allowed : Submodule ℂ D.Raw where
  carrier := {f | D.twist f = f}
  zero_mem' := rfl
  add_mem' {f g} hf hg := congrArg₂ (· + ·) (show D.twist f = f from hf) (show D.twist g = g from hg)
  smul_mem' z f hf := congrArg (z • ·) (show D.twist f = f from hf)

/-- Distinct ordinary classes, including the outer translates of all classes used. -/
structure Spectrum where
  C : Type c
  [finite : Fintype C]
  π : C → HilbertRepresentation.{g,h} D.G
  conjugate : C → C
  involutive : Function.Involutive conjugate

attribute [instance] Spectrum.finite

namespace Spectrum
variable {D} (S : D.Spectrum.{a,g,h,c})

/-- One test realizes simultaneous two-sided compressions. The prescribed
finite sets of smooth `K`-finite vectors must survive the projections. -/
def Compresses : Prop :=
  ∀ (f : GlobalTestFunction D.R)
    (F : ∀ i, Finset ↥(harishChandraSpace D.R (S.π i).toFrechet)),
    ∃ t : D.Raw, ∀ i, ∃ P : (S.π i).Space →L[ℂ] (S.π i).Space,
      ‖P‖ ≤ 1 ∧ P.comp P = P ∧ FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
      (∀ x ∈ F i, P x.val = x.val) ∧
      D.act (S.π i) (D.full t) = (P.comp (D.act (S.π i) f)).comp P

/-- Analytic inputs for the finite family of real tempered representations. -/
structure Regular : Prop where
  admissible : ∀ i, IsAdmissibleLC (S.π i).action D.R.maximalCompact
  unitary : ∀ i, (S.π i).IsUnitary
  irreducible : ∀ i, (S.π i).IsIrreducible
  distinct : ∀ i k, i ≠ k → ¬ (S.π i).IsEquivalent (S.π k)
  characters : ∀ i, HasGlobalCharacter D.R (S.π i) D.μ
  compresses : S.Compresses
  transport : ∀ i, ∃ e : (S.π i).Space ≃L[ℂ] (S.π (S.conjugate i)).Space,
    ∀ g x, e ((S.π i).action g x) = (S.π (S.conjugate i)).action (D.θ g) (e x)

/-- Occurrences in an induction, with an outer-invariant assignment of
ordinary classes to inducing members. The base weights are arguments to `trace`. -/
structure Fibres (M : Type j) where
  member : S.C → M
  invariant : ∀ i, member (S.conjugate i) = member i
  J : M → Type d
  [finite : ∀ m, Fintype (J m)]
  [occurs : ∀ m, Nonempty (J m)]
  slot : ∀ m, J m → S.C
  belongs : ∀ m k, member (slot m k) = m

attribute [instance] Fibres.finite Fibres.occurs

def rawTrace (i : S.C) (f : D.Raw) : ℂ := character (S.π i) D.μ (D.full f)

variable {S} {M : Type j}

/-- The signed sum on the constituents of a single induction. -/
def Fibres.trace (F : S.Fibres M) (w : S.C → ℂ) (m : M) (t : D.allowed) : ℂ :=
  ∑ k, w (F.slot m k) * S.rawTrace (F.slot m k) t.val

end Spectrum
end RealPlace

/-- Separation on ordinary Hecke tests and, after grouping, on invariant tests. -/
def RealLeviSeparationStatement : Prop :=
  ∀ {D : RealPlace.{a,g}} (S : D.Spectrum.{a,g,h,c}), S.Regular →
    LinearIndependent ℂ S.rawTrace ∧
    ∀ {M : Type j} [Fintype M] (F : S.Fibres.{a,g,h,c,j,d} M) (w : S.C → ℂ),
      (∀ i, w i ≠ 0) → (∀ i, w (S.conjugate i) = w i) → LinearIndependent ℂ (F.trace w)

end Langlands.Endoscopy.Tempered.WeakGlobalization
