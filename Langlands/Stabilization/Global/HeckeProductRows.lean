import Langlands.Stabilization.Global.HeckeFamilyProduct
import Langlands.Stabilization.Global.HeckeLocal
import Langlands.Stabilization.Global.HeckePositive

/-! # Localizing the positive character expansion at a finite set of places -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace FamilySystem.PositiveExpansion

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a}

/-- A localization map on the pairs unramified outside `S`. The local
systems may include many more data than the images of the global ones. -/
structure Localization (E : A.PositiveExpansion) where
  τ : HeckeData.Symmetries F G
  S : Finset (Place F)
  U : Finset A.E
  B : A.ProductData τ S U
  system : S → LocalFamily.{j,p}
  loc : ∀ v, ↥U → (system v).E
  source : ∀ v, (system v).tests →ₗ[ℂ] D.localTests τ v.val
  target : ∀ (v : S) (e : U), (system v).Q (loc v e) →ₗ[ℂ]
    (A.H e.val).localTests (A.σ e.val) v.val
  restrictRow : ∀ (v : S) (e : U), ((system v).regular (loc v e) → ℂ) →ₗ[ℂ]
    (A.Regular e.val → ℂ)
  P : ∀ v, LocalFamily.Expansion.{j,p,w,t} (system v)
  R : ∀ v, LocalFamily.Expansion.Rows.{j,p,y,w,t} (P v)
  active : Set E.I
  unramified : ∀ l : active, E.coord l.val ∈ U
  label : active → ∀ v, (P v).I
  coordinate : ∀ (l : active) v, (P v).coord (label l v) = loc v ⟨_, unramified l⟩

namespace Localization
variable {E : A.PositiveExpansion} (K : E.Localization)

abbrev Tests := ∀ v, (K.system v).Fam
abbrev Label := ∀ v, (K.P v).I
abbrev Orbit := ∀ v, (K.R v).Orbit

def assemble (X : K.Tests) (Y : A.Fam) : Prop :=
  K.B.Assembles (fun v e => K.target v e ((X v).val (K.loc v e))) Y

def character (d : K.Label) (X : K.Tests) : ℂ :=
  ∏ v, (K.P v).character (d v) (X v)

def entry (o : K.Orbit) (d : K.Label) : ℂ :=
  ∏ v, (K.R v).entry (o v) (d v)

def leading (d : K.Label) : K.Orbit := fun v => (K.R v).leading (d v)

def contribution (o : K.Orbit) (l : E.I) : ℂ :=
  if h : l ∈ K.active then E.c l * K.entry o (K.label ⟨l,h⟩) else 0

def coefficient (d : K.Label) : ℝ := ∑' l : K.active, if K.label l = d then E.c l.val else 0

/-- Local matching commutes with restriction of orbital rows. The tensor
product preserves bounds, and the outside unit detects unramified vectors. -/
structure Inputs : Prop where
  factors : K.B.Factors
  transfer : ∀ v e f, (K.B.row v e).transfer (K.source v f) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).transfer f)
  stable : ∀ v e g, (K.B.row v e).stable (K.target v e g) =
    K.restrictRow v e (((K.system v).row (K.loc v e)).stable g)
  bounds : ∀ b : ∀ v, (K.system v).Bound, ∃ c : A.FamilyBound,
    ∀ X Y, K.assemble X Y → (∀ v, (b v).Contains (X v)) → c.Contains Y
  tensor : ∀ X Y, K.assemble X Y → ∀ l : K.active,
    E.character l.val Y = K.character (K.label l) X
  ramified : ∀ X Y, K.assemble X Y → ∀ l ∉ K.active, E.character l Y = 0
  interpolation : ∀ v, (K.R v).Interpolates
  sections : ∀ v, (K.R v).Sections
  expansion : ∀ v, (K.R v).Expands

/-- The same product represents the weighted row everywhere and the
unweighted row on any specified finite set of unramified indices. -/
def Realizes (o : K.Orbit) (T : Finset K.active) (Y : A.Fam) : Prop :=
  (∃ X, K.assemble X Y) ∧
  (∀ l, E.term l Y = K.contribution o l) ∧
  ∀ l ∈ T, E.character l.val Y = K.entry o (K.label l)

structure ProductRows : Prop where
  families : ∀ X, ∃! Y, K.assemble X Y
  support : ∀ o, (Function.support (K.contribution o)).Finite
  realize : ∀ o T, ∃ Y, K.Realizes o T Y
  equations : (∀ Y, ∑' l, E.term l Y = 0) → ∀ o, ∑' l, K.contribution o l = 0

/-- Regrouping over the localization fibres, including (3.5.9) and
the grouped form of (3.5.11). -/
structure Grouped : Prop where
  finite : ∀ d, {l : K.active | K.label l = d ∧ E.c l.val ≠ 0}.Finite
  nonneg : ∀ d, 0 ≤ K.coefficient d
  zero : ∀ d, K.coefficient d = 0 ↔ ∀ l : K.active, K.label l = d → E.c l.val = 0
  tests : ∀ X Y, K.assemble X Y →
    HasSum (fun d => (K.coefficient d : ℂ) * K.character d X) (∑' l, E.term l Y)
  orbits : ∀ o,
    HasSum (fun d => (K.coefficient d : ℂ) * K.entry o d) (∑' l, K.contribution o l)

end Localization
end FamilySystem.PositiveExpansion

def HeckeProductRowsStatement : Prop :=
  PlaceTestsStatement → HeckeFamilyProductStatement.{u,i,r} →
  HeckeLocalStatement.{j,p,w,t,y} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
    (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E),
    E.Bounded → (∀ Y, (Function.support fun l => E.term l Y).Finite) → K.Inputs →
    K.ProductRows ∧ ((∀ v, (K.R v).Triangular) → K.Grouped)

end Langlands.Stabilization.Global
