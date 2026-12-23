import Langlands.Stabilization.Geometric.UnipotentCoefficientExtraction
import Langlands.GroupScheme.SpecialLinearBaseChange

/-! # Split `SL₂` with trivial central data: the two central unipotent translates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus.UnramifiedProduct

variable {F : Type u} [Field F] [NumberField F]

/-- Split `SL₂` over `F` with trivial central data: a single component, isomorphic to the
special linear group of rank two, a trivial central torus and the trivial character. -/
structure SplitSL2Data (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character) where
  single : Subsingleton G.Index
  ambient : ∀ i, (G.component i).G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  trivialTorus : ∀ U : Over (Spec (CommRingCat.of F)), Subsingleton (U ⟶ Z.Z.toGrp.X)
  trivialCharacter : ∀ z, ζ.character z = 1

namespace SplitSL2Data

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (X : SplitSL2Data G Z ζ)

/-- The local component at `v` identified with split `SL₂` over the completion, by base
change of `ambient` along the localization of the component. -/
def localIso (v : Place F) (i : G.Index) :
    ((G.localGroup v).component ((G.localization v).index i)).G ≅
      SpecialLinear.groupScheme (Fin 2) (CommRingCat.of (AtPlace F v)) :=
  ((G.localization v).component i).iso.symm ≪≫
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).mapIso (X.ambient i) ≪≫
      SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F (AtPlace F v))

/-- The standard two-dimensional representation of the local component. -/
def standard (v : Place F) (i : G.Index) :
    MatrixRepresentation ((G.localGroup v).component ((G.localization v).index i)).G (Fin 2) :=
  (X.localIso v i).hom ≫ SpecialLinear.inclusion (Fin 2) (CommRingCat.of (AtPlace F v))

/-- The matrix of a local rational point in the standard representation. -/
def localMatrix (v : Place F) (i : G.Index)
    (x : ((G.localGroup v).component ((G.localization v).index i)).points) :
    Matrix (Fin 2) (Fin 2) (AtPlace F v) :=
  ((X.standard v i).rationalMatrix x : Matrix (Fin 2) (Fin 2) (AtPlace F v))

/-- The local points at `v` whose trace in the standard representation lies in `B`. -/
def traceSet (v : Place F) (B : Set (AtPlace F v)) :
    Set (G.localGroup v).toMultipleGroup.points :=
  {x | ∃ (i : G.Index) (y : ((G.localGroup v).component ((G.localization v).index i)).points),
    x = ⟨(G.localization v).index i, y⟩ ∧ (X.localMatrix v i y).trace ∈ B}

end SplitSL2Data

/-- STF III §9, pp. 130–131, for split `SL₂` with trivial central data at `V = S`, with a
finite place `q ∈ S`. There are exactly two central classes, `1` and a class `m` acting by
`-1` at `q`. Cutting a test by a trace condition at `q` that holds at `2` and fails at `-2`
keeps the evaluations at the identity translate and kills those at the other one. Hence
(9.3) and (9.4) split into the vanishing of each translated sum, and the coefficient
comparison follows from linear independence of the evaluations at the identity translate. -/
def SL2CentralSeparationStatement
    (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (X : SplitSL2Data G Z ζ)
    (S : Finset (Place F)) (T : GeometricTests ζ S) (D : DistributionBasis ζ S T)
    (C : CoefficientFamilies.{u,v,w,r} D) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (_hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩) : Prop :=
  let w : S := ⟨Sum.inr q, hq⟩
  let τ := Q.classTranslate T hT
  let I := emptyIndexed D
  let u₀ := emptyUnit D
  let E := fun (z : Q.BoundedQuotient Z S) (f : T.space) =>
    I.translateEndoscopicUnipotentForm C Q hT C u₀ z f -
      I.translateUnipotentForm C Q hT u₀ z f
  let cut := fun (B : Set (AtPlace F (.inr q))) (f : T.space) =>
    ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹'
      X.traceSet (.inr q) B).indicator f.val
  (∃ m : Q.BoundedQuotient Z S, m ≠ 1 ∧ (∀ y, y = 1 ∨ y = m) ∧
    ∀ i, X.localMatrix (.inr q) i
      (Q.atComponent (.inr q) ((G.localization (.inr q)).index i) (Quotient.out m).val) = -1) ∧
  (∃ B : Set (AtPlace F (.inr q)), IsClopen B ∧ (2 : AtPlace F (.inr q)) ∈ B ∧
    (-2 : AtPlace F (.inr q)) ∉ B) ∧
  (∀ B : Set (AtPlace F (.inr q)), IsClopen B → (2 : AtPlace F (.inr q)) ∈ B →
    (-2 : AtPlace F (.inr q)) ∉ B →
    Z.StableClopen (.inr q) (X.traceSet (.inr q) B) ∧
    ∀ f : T.space, ∃ g : T.space, g.val = cut B f ∧ T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels w → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip,
          D.invariant α (τ y g) = if y = 1 then D.invariant α (τ y f) else 0) ∧
        (∀ β ∈ D.ΔEunip,
          D.endoscopic β (τ y g) = if y = 1 then D.endoscopic β (τ y f) else 0)) ∧
  ((∀ f ∈ T.adm, (∑ᶠ z, E z f) = 0) → ∀ f ∈ T.adm, ∀ z, E z f = 0) ∧
  (C.EllipticInputs →
    LinearIndependent ℂ (fun α : ↥C.ΓEunip => fun f : ↥T.adm => D.invariant α.val f.val) →
    (∀ f ∈ T.adm, (∑ᶠ z, E z f) = 0) → ∀ α ∈ C.ΓEunip, C.aEndEll α = C.aEll α) ∧
  ∀ h : G.toMultipleGroup.IsQuasiSplit,
    let B := fun (z : Q.BoundedQuotient Z S) (f : T.space) =>
      I.translateStableUnipotentForm C Q hT C h u₀ z f
    (D.StableOrbitalKernels w →
      (∀ f ∈ T.adm ⊓ D.stablyNull, (∑ᶠ z, B z f) = 0) →
        ∀ f ∈ T.adm ⊓ D.stablyNull, ∀ z, B z f = 0) ∧
    (D.StableOrbitalKernels w →
      LinearIndependent ℂ (fun β : ↥(C.ΔEunip \ C.Δunip) =>
        fun f : ↥(T.adm ⊓ D.stablyNull) => D.endoscopic β.val f.val) →
      (∀ f ∈ T.adm ⊓ D.stablyNull, (∑ᶠ z, B z f) = 0) →
        ∀ β ∈ C.ΔEunip, β ∉ C.Δunip → C.bEll h β = 0)

end Langlands.Stabilization.Geometric
