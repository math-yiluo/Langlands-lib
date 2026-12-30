import Langlands.Stabilization.Descent.CoveringChart

/-! # From the local branch identities to the product in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.Weighted.OrbitalGerm Filter
open CoveringChart DescentIndividual DescentIndividual.Product
open scoped Classical Nonstandard.Local

universe u v w

namespace CoveringBranches

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P : DescentPlaces F} {R : Finset P.D.Y} {M : Presentations.{u}} {r : M.Row V}

/-- Local representatives for the relevant double classes and a finite
expansion with common auxiliary tests and scalar coefficients. -/
structure Terms (T : Coordinates r) (Y : DescentAssembly.Family.{v,w} P V R) (h : Y.H) where
  pull : (Y.o h).group.stable.Q →ₗ[ℂ] r.model.U.input.stable.Q
  branches : T.germs.BranchSum
  factors : branches.Factors
  classes : ∀ a, Relevant Y h a ≃ (branches.R a).Y
  J : Type
  [terms : Fintype J]
  coeff : J → ℂ
  aux : J → ∀ a, (branches.R a).aux.Q
  source : J → r.model.U.input.stable.Q
  target : J → Y.Profiles h → r.model.U.input.stable.Q

namespace Terms

attribute [instance] terms

variable {T : Coordinates r} {Y : DescentAssembly.Family.{v,w} P V R} {h : Y.H}
  (N : Terms T Y h)

def profile (x : Y.Profiles h) : N.branches.Index := fun a => N.classes a (entry x a)

/-- The component index is measured on the whole tuple. The local
factorization of this index belongs to `factors`. -/
def Normalization (j : ∀ x : Y.Profiles h, (Y.row h x).J) : Prop :=
  (∀ x : Y.Profiles h, Y.c x.val = (N.branches.degree (N.profile x) : ℝ)⁻¹) ∧
  (∀ x : Y.Profiles h, (Y.row h x).δ (j x) = ∏ a, N.branches.delta a (N.profile x a))

/-- Both expansions take place modulo the stable group germ kernel.
Only the local quotient classes of the factors are prescribed. -/
def Realizes : Prop :=
  let K := vanishing r.model.U.input.stable T.near
  (r.model.U.stableClass r.tests.val.1 - ∑ b, N.coeff b • N.source b) ∈ K ∧
  (∀ x : Y.Profiles h,
    (N.pull (Y.row h x).f - ∑ b, N.coeff b • N.target b x) ∈ K) ∧
  (∀ b, T.Represents (N.source b) fun a =>
    ((r.model.D.data a).stableKernel (T.germs.p a) (T.germs.q a)).mkQ
      (N.factors.first a (N.aux b a))) ∧
  (∀ b x, T.Represents (N.target b x) fun a =>
    (N.branches.R a).transfer (N.profile x a) (N.aux b a))

def Pullback : Prop :=
  (CoveringGerm.form r).comp N.pull = (↑(Y.o h).τ : ℂ)⁻¹ • (Y.o h).unipotent

end Terms
end CoveringBranches

open CoveringBranches

/-- Construction of the product laws from the exponential chart, the
stable pullback and the local weighted orbital formula. -/
def CoveringBranchesStatement : Prop :=
  CoveringChartStatement.{u} → CoveringGermStatement.{u} → NonstandardGermStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {P : DescentPlaces F} [Fintype (P.Profile V)] {R : Finset P.D.Y}
    {Y : DescentAssembly.Family.{v,w} P V R} {h : Y.H}
    {M : Presentations.{u}} {r : M.Row V} {T : Coordinates r}
    (N : Terms T Y h) (j : ∀ x : Y.Profiles h, (Y.row h x).J),
    V.Nonempty → ∀ n, M.Below n → inductionBound r.T < n →
    T.Products → T.Decomposes → N.Pullback → N.Normalization j →
    N.Realizes → N.factors.Orbital →
    ∃ B : Product Y h r, B.near = T.near ∧ B.D = CoveringGerm.form r ∧
      B.pull = N.pull ∧ B.Laws j

end Langlands.Stabilization.Descent
