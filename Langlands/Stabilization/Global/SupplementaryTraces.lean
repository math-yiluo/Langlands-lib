import Langlands.Stabilization.Global.CompatibleFamily
import Langlands.Stabilization.Global.PlaceTests
import Langlands.Stabilization.Global.OrbitSums
import Langlands.Analysis.OperatorTrace
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharacters

/-! # Character traces and the vanishing argument at a distinguished place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global

universe u i r s h m j v w t o p k z y

section Traces

variable {H : Type} [Group H] [TopologicalSpace H]

/-- Haar coordinates for the integrated operators. -/
structure HaarData (H : Type) [Group H] [TopologicalSpace H] where
  [measurable : MeasurableSpace H]
  [borel : BorelSpace H]
  vol : Measure H
  [haar : vol.IsHaarMeasure]

/-- Hilbert realization and integrated action on the specified subspace of tests.
Unitarity is not imposed on the representation. -/
structure TestAction (M : HaarData H) (Q : Submodule ℂ (H → ℂ)) where
  V : Type z
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  π : H →* (V →L[ℂ] V)
  continuous : IsContinuousRepresentation π
  act : Q → V →L[ℂ] V
  integrable : ∀ f : Q, ∀ a : V, by
    letI := M.measurable
    exact Integrable (fun x => f.val x • π x a) M.vol
  integrated : ∀ f : Q, ∀ a, act f a = by
    letI := M.measurable
    exact ∫ x, f.val x • π x a ∂M.vol
  traceClass : ∀ f, IsTraceClass (act f)

attribute [instance] TestAction.norm TestAction.inner TestAction.complete

variable {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}

/-- One lift representing a class in the local character basis, Arthur (3.5.3). -/
structure LiftedTrace (M : HaarData H) (Q : Submodule ℂ (H → ℂ)) where
  induction : TestAction.{y} M Q
  extension : Type
  [group : Group extension]
  [finite : Fintype extension]
  Z : Subgroup extension
  central : Z ≤ Subgroup.center extension
  χ : Z →* ℂˣ
  R : extension →* (induction.V →L[ℂ] induction.V)
  commutes : ∀ r x, Commute (R r) (induction.π x)
  scalar : ∀ z : Z, ∀ a, R z.val a = ((χ z)⁻¹ : ℂˣ).val • a
  lift : extension
  essential : RGroup.Essential Z χ lift
  normalized : lift ∈ Z → lift = 1
  traceClass : ∀ f, IsTraceClass (R lift ∘L induction.act f)

attribute [instance] LiftedTrace.group LiftedTrace.finite

def LiftedTrace.value (T : LiftedTrace M Q) (f : Q) : ℂ :=
  operatorTrace (T.R T.lift ∘L T.induction.act f)

end Traces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {C : ComponentTerms.{s,h}}

namespace FamilySystem

/-- A Hecke bound on a finite set of coordinates, with all other tests zero. -/
structure FamilyBound (A : FamilySystem.{u,i,r} D L a) where
  active : Finset A.E
  bound : ∀ e ∈ active, (A.H e).Bound

variable {A : FamilySystem.{u,i,r} D L a}

def FamilyBound.Contains (b : A.FamilyBound) (X : A.Fam) : Prop :=
  (∀ e ∉ b.active, A.member e X = 0) ∧
    ∀ e (he : e ∈ b.active), (A.H e).HasBound (b.bound e he) (A.member e X).val

/-- A presentation of all pieces by nonnegative sums of irreducible characters.
The same datum can occur in more than one piece. -/
structure Expansion (A : FamilySystem.{u,i,r} D L a) (B : SpectralSide.{s,h,m,j} C) where
  families : B.Fam ≃ A.Fam
  coord : B.J → A.E
  volume : ∀ e, HaarData (AdelicGroupPoints F (A.group e))
  I : Type k
  part : I → B.J
  rep : ∀ l : I, TestAction.{z} (volume (coord (part l)))
    ((A.H (coord (part l))).symmetric (A.σ (coord (part l))))
  irreducible : ∀ l, IsTopologicallyIrreducible (rep l).π
  c : I → ℝ
  nonneg : ∀ l, 0 ≤ c l

namespace Expansion
variable {B : SpectralSide.{s,h,m,j} C} (E : A.Expansion B)

def character (l : E.I) (X : B.Fam) : ℂ :=
  operatorTrace ((E.rep l).act (A.member (E.coord (E.part l)) (E.families X)))

def term (l : E.I) (X : B.Fam) : ℂ := E.c l * E.character l X

def Bounded : Prop :=
  ∀ b : A.FamilyBound, ∃ U : Finset E.I, ∀ X, b.Contains (E.families X) →
    ∀ l ∉ U, E.term l X = 0

def Presents : Prop := ∀ j X, B.piece j X = ∑' l, if E.part l = j then E.term l X else 0

end Expansion

/-- Realization of the distinguished member and of the local virtual traces. -/
structure AtPlace (A : FamilySystem.{u,i,r} D L a) (e : A.E) (q : Place F)
    (P : PlaceExpansion.{s,h,v,w,t,o,p} C) where
  split : (A.H e).Splits (A.σ e) q
  test : C.H ≃ A.Test e
  here : P.Hv ≃ ↥((A.H e).localTests (A.σ e) q)
  away : P.Hw ≃ ↥((A.H e).awayTests (A.σ e) q)
  product : ∀ f g, test (P.prod f g) = (A.H e).prodAt (A.σ e) q split (here f) (away g)
  volume : HaarData (PlaceGroupPoints F (A.group e) q)
  basis : P.T → LiftedTrace.{y} volume ((A.H e).localTests (A.σ e) q)
  theta : ∀ τ f, P.Θ τ f = (basis τ).value (here f)
  trivial : ∀ τ, P.trivialR τ ↔ (basis τ).lift ∈ (basis τ).Z

namespace Expansion
variable {B : SpectralSide.{s,h,m,j} C} (E : A.Expansion B)
  (P : PlaceExpansion.{s,h,v,w,t,o,p} C)

/-- A finite linear combination of compatible families whose distinguished
member is a product. The complementary test can vary between summands. -/
structure Probe (B : SpectralSide.{s,h,m,j} C) (P : PlaceExpansion.{s,h,v,w,t,o,p} C) where
  size : ℕ
  X : Fin size → B.Fam
  f : Fin size → P.Hv
  g : Fin size → P.Hw
  product : ∀ b, B.member (X b) = P.prod (f b) (g b)
  coeff : Fin size → ℂ

def Probe.eval {P : PlaceExpansion.{s,h,v,w,t,o,p} C} (Q : Probe B P) (φ : B.Fam → ℂ) :=
  ∑ b, Q.coeff b * φ (Q.X b)

/-- Isolation is needed only at the leading orbits. The factors in each row
are the local standard-character coefficients, with a positive multiplicity. -/
structure OrbitBlock (U : Finset P.T) where
  indices : Finset E.I
  S : Finset (Place F)
  Rank : Type
  [order : PartialOrder Rank]
  weight : E.I → S → Rank
  probe : E.I → Probe B P
  kills : ∀ i ∈ indices, ∀ τ ∈ U, ¬P.trivialR τ → ∀ d : P.Hw → ℂ,
    ∑ b, (probe i).coeff b * (d ((probe i).g b) * P.Θ τ ((probe i).f b)) = 0
  outside : ∀ i ∈ indices, ∀ l ∉ indices, (probe i).eval (E.term l) = 0
  terms : E.I → Finset ℕ
  source : ℕ → E.I
  n : ℕ → S → ℂ
  mult : ℕ → ℝ
  entries : ∀ i ∈ indices, ∀ l ∈ indices, (probe i).eval (E.character l) =
    ∑ b ∈ terms i, if source b = l then (∏ q, n b q) * mult b else 0
  positive : ∀ i ∈ indices, ∀ b ∈ terms i, source b ∈ indices ∧ 0 < mult b
  diagonal : ∀ i ∈ indices, ∃ b ∈ terms i, source b = i ∧ ∀ q, n b q ≠ 0
  triangular : ∀ i ∈ indices, ∀ b ∈ terms i, ∀ q, n b q ≠ 0 →
    weight i q ≤ weight (source b) q ∧ (weight i q = weight (source b) q → 0 < n b q)

def Isolates : Prop := ∀ (U : Finset P.T) (l : E.I),
  ∃ R : E.OrbitBlock P U, l ∈ R.indices

end Expansion
end FamilySystem

/-- Reduction of supplementary vanishing on each actual piece to leading orbit
probes and local interpolation. The conclusion also kills the individual weights. -/
def SupplementaryTracesStatement : Prop :=
  LeadingOrbitSumsStatement.{k,k,0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{s,h}} (A : FamilySystem.{u,i,r} D L a) (e : A.E) (q : Place F)
    (B : SpectralSide.{s,h,m,j} C) (P : PlaceExpansion.{s,h,v,w,t,o,p} C)
    (E : FamilySystem.Expansion.{u,i,r,s,h,m,j,k,z} A B)
    (Y : FamilySystem.AtPlace.{u,i,r,s,h,v,w,t,o,p,y} A e q P),
    (∀ X, Y.test (B.member X) = A.member e (E.families X)) →
    Function.Surjective (A.member e) → E.Presents → E.Bounded → E.Isolates P →
    (∀ U : Finset P.T, ∀ τ ∈ U, ∃ f, ∀ ρ ∈ U, (Y.basis ρ).value f = if ρ = τ then 1 else 0) →
    B.Embeds ∧ B.SupplementaryVanishing P ∧
      ∀ (U : Finset P.T) (d : P.T → P.Hw → ℂ),
        (∀ τ ∈ U, P.trivialR τ → ∀ g, d τ g = 0) →
        (∀ X f g, B.member X = P.prod f g → B.lhs X = ∑ τ ∈ U, d τ g * P.Θ τ f) →
        ∀ l, E.c l = 0

end Langlands.Stabilization.Global
