import Langlands.Endoscopy.Tempered.WhittakerProductStatement
import Langlands.Endoscopy.Tempered.NormProductStatement
import Langlands.Endoscopy.Tempered.CharacterProductStatement
import Langlands.Endoscopy.Tempered.LeviProductTransferStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered.DirectProduct
open SimultaneousTransfer HarmonicAnalysis TraceFormula MeasureTheory QuotientIntegration
open scoped SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type u} [Fintype I] [DecidableEq I]

/-- The single datum supplies the ingredients of the absolute formula on its
strongly regular matching locus. -/
structure Formula (d : Geometry F) where
  action : WhittakerData F
  terms : ∀ y δ, d.Strong y → d.Matches y δ → Pieces F

/-- The same formula on the product group in point coordinates. -/
structure ProductFormula (D : I → Geometry F) where
  action : WhittakerData F
  terms : ∀ y δ, productStrong D y → productMatches D y δ → Pieces F

open Classical in
def Formula.delta {d : Geometry F} (A : Formula d) (ε : Epsilon F)
    (y : d.target) (δ : d.source) : ℂ :=
  if h : d.Strong y ∧ d.Matches y δ then (A.terms y δ h.1 h.2).absolute ε A.action else 0

open Classical in
def ProductFormula.delta {D : I → Geometry F} (B : ProductFormula D) (ε : Epsilon F)
    (y : ∀ i, (D i).target) (δ : ∀ i, (D i).source) : ℂ :=
  if h : productStrong D y ∧ productMatches D y δ then
    (B.terms y δ h.1 h.2).absolute ε B.action else 0

variable (D : I → Geometry F)

/-- Compatibility of auxiliary choices, on the raw pieces of the formula. -/
structure FormulaBlocks (ε : Epsilon F) (A : ∀ i, Formula (D i)) (B : ProductFormula D) where
  domain : ∀ i, (A i).action.character ∈ ε.domain
  source : ActionBlocks B.action.fixedSource (fun i => (A i).action.fixedSource)
  target : ActionBlocks B.action.target (fun i => (A i).action.target)
  pieces : ∀ y δ (hs : productStrong D y) (hm : productMatches D y δ)
    (s : ∀ i, (D i).Strong (y i)) (m : ∀ i, (D i).Matches (y i) (δ i)),
    PieceBlocks (B.terms y δ hs hm) (fun i => (A i).terms (y i) (δ i) (s i) (m i))

abbrev twists := fun i => (D i).aut.toMonoidHom
abbrev projections := fun i => (D i).aux.project
abbrev parameters := fun i => (D i).index

local instance quotientMeasurable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    MeasurableSpace (LeftQuotient H) := borel _

local instance quotientBorel {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

variable [∀ i, AlgebraicGeometry.IsAffine (D i).G.X.left]
  [∀ i, AlgebraicGeometry.IsAffine (D i).J.X.left]
  {dg : ∀ i, Measure (D i).source} {dj : ∀ i, Measure (D i).target}
  (S : LeviOrbitFamily.{u,u,w,u} (parameters D) dg (twists D))
  (T : LeviOrbitFamily.{u,u,z,u} (parameters D) dj (fun i => MonoidHom.id (D i).target))

/-- The KS source sum uses the product's own absolute transfer factor. -/
def sourceSum (B : ProductFormula D) (ε : Epsilon F) (y₀ : ∀ i, (D i).index)
    (f : SchwartzBruhat (∀ i, (D i).source)) : ℂ :=
  ∑ r : ∀ i, S.R i (y₀ i), B.delta ε (values D y₀) (fun i => S.point i (y₀ i) (r i)) *
    twistedOrbitalIntegral (piTwist (twists D)) (fun i => S.point i (y₀ i) (r i))
      (S.atTuple y₀ r).quotient f

/-- The stable sum uses one unweighted orbital integral per rational class. -/
def stableSum (y₀ : ∀ i, (D i).index) (h : SchwartzBruhat (∀ i, (D i).target)) : ℂ :=
  ∑ r : ∀ i, T.R i (y₀ i), twistedOrbitalIntegral
    (piTwist fun i => MonoidHom.id (D i).target) (fun i => T.point i (y₀ i) (r i))
    (T.atTuple y₀ r).quotient h

/-- The orbital equalities on the strong locus in compactly supported test spaces. -/
def OrbitalMatch (B : ProductFormula D) (ε : Epsilon F)
    (f : SchwartzBruhat (∀ i, (D i).source)) (h : SchwartzBruhat (∀ i, (D i).target)) : Prop :=
  ∀ y₀, sourceSum D S B ε y₀ f = stableSum D T y₀ h

/-- Integrability for arbitrary compactly supported tests on the products. -/
def ProductIntegrability : Prop :=
  (∀ (y₀ : ∀ i, (D i).index) (r : ∀ i, S.R i (y₀ i)) (f : SchwartzBruhat (∀ i, (D i).source)),
    Integrable (twistedOrbitFunction (piTwist (twists D))
      (fun i => S.point i (y₀ i) (r i)) f) (S.atTuple y₀ r).quotient) ∧
  (∀ (y₀ : ∀ i, (D i).index) (r : ∀ i, T.R i (y₀ i)) (h : SchwartzBruhat (∀ i, (D i).target)),
    Integrable (twistedOrbitFunction (piTwist fun i => MonoidHom.id (D i).target)
      (fun i => T.point i (y₀ i) (r i)) h) (T.atTuple y₀ r).quotient)

/-- Comparison for general tests and evaluation on pure tensors. -/
def LeviComparison (B : ProductFormula D) (ε : Epsilon F) : Prop :=
  ProductLists D S.point T.point ∧
  (∀ y₀ f, sourceSum D S B ε y₀ f = S.productSum y₀ f) ∧
  (∀ y₀ h, stableSum D T y₀ h = T.productSum y₀ h) ∧
  (∀ f h, OrbitalMatch D S T B ε f h ↔ ∀ y₀, S.productSum y₀ f = T.productSum y₀ h) ∧
  (∀ y₀, (¬ ∃ δ, productMatches D (values D y₀) δ) →
    (∀ f, sourceSum D S B ε y₀ f = 0) ∧
    ∀ f h, OrbitalMatch D S T B ε f h → stableSum D T y₀ h = 0) ∧
  (∀ y₀ (f : ∀ i, SchwartzBruhat (D i).source),
    sourceSum D S B ε y₀ (SchwartzBruhat.piTensor f) = ∏ i, S.factorSum i (y₀ i) (f i)) ∧
  (∀ y₀ (h : ∀ i, SchwartzBruhat (D i).target),
    stableSum D T y₀ (SchwartzBruhat.piTensor h) = ∏ i, T.factorSum i (y₀ i) (h i)) ∧
  ∀ (f : ∀ i, SchwartzBruhat (D i).source) (h : ∀ i, SchwartzBruhat (D i).target),
    (∀ i a, S.factorSum i a (f i) = T.factorSum i a (h i)) →
    OrbitalMatch D S T B ε (SchwartzBruhat.piTensor f) (SchwartzBruhat.piTensor h)

/-- Absolute transfer on the product chart and its application to Levi orbital sums. -/
def GeometricProductTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I : Type u} [Fintype I] [DecidableEq I]
    (D : I → Geometry F), (∀ i, (D i).UniqueClass) →
    ∀ (ε : Epsilon F) (A : ∀ i, Formula (D i)) (B : ProductFormula D),
    FormulaBlocks D ε A B →
    (∀ y δ, B.delta ε y δ = ∏ i, (A i).delta ε (y i) (δ i)) ∧
    (∀ (κ : ∀ i, (projections D i).ker →* ℂˣ),
      (∀ i, TransferLaw (projections D i) (κ i) (twists D i) 1 ((A i).delta ε)) →
      ∀ y y' (e : MonoidHom.piMap (projections D) y' = MonoidHom.piMap (projections D) y) x δ,
        B.delta ε y' (twistedConj (piTwist (twists D)) x δ) =
          (auxiliaryProduct (projections D) κ (liftDifference (MonoidHom.piMap (projections D)) e) : ℂ)⁻¹ *
            B.delta ε y δ) ∧
    (∀ (U : ∀ i, Subgroup (D i).source) (χ : ∀ i, U i →* ℂˣ),
      (∀ i, PreservesCharacter (twists D i) (U i) (χ i)) →
      PreservesCharacter (piTwist (twists D)) (Subgroup.pi Set.univ U) (whittakerCharacter U χ)) ∧
    ∀ [∀ i, AlgebraicGeometry.IsAffine (D i).G.X.left]
      [∀ i, AlgebraicGeometry.IsAffine (D i).J.X.left]
      (dg : ∀ i, Measure (D i).source) [∀ i, (dg i).IsHaarMeasure]
      (dj : ∀ i, Measure (D i).target) [∀ i, (dj i).IsHaarMeasure]
      (S : LeviOrbitFamily.{u,u,w,u} (parameters D) dg (twists D))
      (T : LeviOrbitFamily.{u,u,z,u} (parameters D) dj (fun i => MonoidHom.id (D i).target)),
      (∀ i, Continuous (twists D i)) → ProductIntegrability D S T → ClassLists D S.point T.point →
      (∀ i a r, S.weight i a r = (A i).delta ε a.val (S.point i a r)) →
      (∀ i a r, T.weight i a r = 1) → LeviComparison D S T B ε

end Langlands.Endoscopy.Tempered.DirectProduct
