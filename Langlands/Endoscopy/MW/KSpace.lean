import Langlands.Stabilization.Geometric.Frame
import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Real twisted K-spaces in rational coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

abbrev RealTest := Over (Spec (CommRingCat.of ℝ))
abbrev Gamma := Field.absoluteGaloisGroup ℝ
abbrev Cochain (A : Component ℝ) := Gamma → (barSpec ℝ ⟶ A.sc.X)

/-- Fixedness after projection, with the coboundary taken in the whole group. -/
def FixedImage (A : Component ℝ) (θ : A.G ≅ A.G) (c : Cochain A) : Prop :=
  ∃ g : barSpec ℝ ⟶ A.G.X, ∀ σ : Gamma,
    A.project (c σ) ≫ θ.hom.hom.hom = g⁻¹ * A.project (c σ) * (galArrow σ ≫ g)

/-- The point with coordinate `g` is rational for descent twisted by `c`. -/
def Descends (A : Component ℝ) (θ : A.G ≅ A.G) (c : Cochain A)
    (g : barSpec ℝ ⟶ A.G.X) : Prop :=
  ∀ σ : Gamma, g * (A.project (c σ) ≫ θ.hom.hom.hom) =
    A.project (c σ) * (galArrow σ ≫ g)

/-- Simply connected cocycles whose projected class is fixed by the twisting action. -/
abbrev FixedCocycle (A : Component ℝ) (θ : A.G ≅ A.G) :=
  {c : Cochain A // Frame.IsCocycle A c ∧ FixedImage A θ c}

/-- Equality after mapping to `H¹(ℝ,G)`. In particular the witness may lie outside
 the image of the simply connected cover. -/
def projectedSetoid (A : Component ℝ) (θ : A.G ≅ A.G) : Setoid (FixedCocycle A θ) where
  r c d := Frame.SameImage A c.val d.val
  iseqv := by
    constructor
    · exact fun c => ⟨1, fun σ => by rw [MonObj.comp_one, inv_one, one_mul, mul_one]⟩
    · rintro c d ⟨g, hg⟩
      refine ⟨g⁻¹, fun σ => ?_⟩
      rw [hg, GrpObj.comp_inv]
      group
    · rintro c d e ⟨g, hg⟩ ⟨h, hh⟩
      refine ⟨h * g, fun σ => ?_⟩
      rw [hh, hg, MonObj.comp_mul, mul_inv_rev]
      simp only [mul_assoc]

/-- The intersection of the simply connected image with the fixed locus in `H¹(ℝ,G)`. -/
abbrev FixedClasses (A : Component ℝ) (θ : A.G ≅ A.G) := Quotient (projectedSetoid A θ)

/-- The geometric isomorphisms of twisted spaces above an Arthur frame.
`shift i j` is the image in component `i` of the chosen origin in `j`. -/
structure SpaceMaps {I : Type} {C : I → Component ℝ} (f : Frame C)
    (θ : ∀ i, (C i).G ≅ (C i).G) where
  shift : ∀ i (_j : I), barSpec ℝ ⟶ (C i).G.X
  intertwine : ∀ i j {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (C j).G.X),
    (f.ψ i j).toFun a (x ≫ (θ j).hom.hom.hom) * (a ≫ shift i j) =
      (a ≫ shift i j) * ((f.ψ i j).toFun a x ≫ (θ i).hom.hom.hom)
  descent : ∀ i j, Descends (C i) (θ i) (f.u i j) (shift i j)
  compose : ∀ i j k, shift i k = (f.ψ i j).toFun (𝟙 _) (shift j k) * shift i j

namespace SpaceMaps
variable {I : Type} {C : I → Component ℝ} {f : Frame C}
  {θ : ∀ i, (C i).G ≅ (C i).G} (s : SpaceMaps f θ)

/-- The space isomorphism over the algebraic closure on any test scheme. -/
def transport (i j : I) {T : RealTest} (a : T ⟶ barSpec ℝ) :
    (T ⟶ (C j).G.X) ≃ (T ⟶ (C i).G.X) :=
  ((f.ψ i j).toFun a).toEquiv.trans (Equiv.mulRight (a ≫ s.shift i j))

/-- The full two-sided action, descent and composition laws in rational charts. -/
def Compatible : Prop :=
  (∀ i j {T U : RealTest} (a : T ⟶ barSpec ℝ) (b : U ⟶ T) (x : T ⟶ (C j).G.X),
    s.transport i j (b ≫ a) (b ≫ x) = b ≫ s.transport i j a x) ∧
  (∀ i j {T : RealTest} (a : T ⟶ barSpec ℝ) (g x h : T ⟶ (C j).G.X),
    s.transport i j a (g * x * (h ≫ (θ j).hom.hom.hom)) =
      (f.ψ i j).toFun a g * s.transport i j a x *
        ((f.ψ i j).toFun a h ≫ (θ i).hom.hom.hom)) ∧
  (∀ i j (σ : Gamma) {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (C j).G.X),
    let h := (C i).project (a ≫ f.u i j σ)
    s.transport i j a x = h * s.transport i j (a ≫ galArrow σ) x *
      (h ≫ (θ i).hom.hom.hom)⁻¹) ∧
  ∀ i j k {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (C k).G.X),
    s.transport i k a x = s.transport i j a (s.transport j k a x)

end SpaceMaps

/-- The real K-space before the common Weil class and finite order condition.
The coordinate `1` is a real point on each component. -/
structure KSpace where
  family : MultipleGroup ℝ
  frame : Frame family.component
  member : frame ∈ family.frames
  θ : ∀ i, (family.component i).G ≅ (family.component i).G
  maps : SpaceMaps frame θ
  cocycle : ∀ i j, Frame.IsCocycle (family.component i) (frame.u i j)
  enumerate : ∀ i c, Frame.IsCocycle (family.component i) c →
    FixedImage (family.component i) (θ i) c →
    ∃! j, Frame.SameImage (family.component i) c (frame.u i j)

namespace KSpace
variable (K : KSpace)

/-- The underlying disjoint union with one rational chart per component. -/
abbrev points := K.family.points

/-- The twisted actions at a given component. -/
def space (i : K.family.Index) := rationalTwist (K.θ i)

def Semisimple (p : K.points) : Prop := TwistedSemisimple (K.θ p.1) p.2

def StronglyRegular (p : K.points) : Prop := Nonempty (RegularModel (K.θ p.1) p.2)

/-- Geometric conjugacy between possibly different components. -/
def Conjugate (p q : K.points) : Prop :=
  ∃ g : barSpec ℝ ⟶ (K.family.component p.1).G.X,
    K.maps.transport p.1 q.1 (𝟙 _) ((K.family.component q.1).G.constantPoint q.2 _) =
      g * (K.family.component p.1).G.constantPoint p.2 _ * (g ≫ (K.θ p.1).hom.hom.hom)⁻¹

/-- Identity twists and the group maps themselves as space maps. -/
def Ordinary : Prop := (∀ i, K.θ i = Iso.refl _) ∧ ∀ i j, K.maps.shift i j = 1

end KSpace

/-- Coordinate description of I.1.11(1)–(5), including independence of the origin. -/
def KSpaceCoordinatesStatement : Prop :=
  (∀ (A : Component ℝ) (θ : A.G ≅ A.G) (c : Cochain A),
    (FixedImage A θ c ↔ ∃ g, Descends A θ c g) ∧
    ∀ p : A.points, FixedImage A (adjointAt θ p) c ↔ FixedImage A θ c) ∧
  ∀ K : KSpace, K.maps.Compatible ∧
    (∀ i, ∃ e : K.family.Index ≃ FixedClasses (K.family.component i) (K.θ i),
      ∀ j, ∃ h, e j = Quotient.mk (projectedSetoid _ _) ⟨K.frame.u i j, h⟩) ∧
    ∀ i c, Frame.IsCocycle (K.family.component i) c →
      (FixedImage (K.family.component i) (K.θ i) c ↔
        ∃! j, Frame.SameImage (K.family.component i) c (K.frame.u i j))

/-- The ordinary specialization preserves the entire multiple group and the chosen frame. -/
def OrdinaryKSpaceStatement : Prop :=
  (∀ (G : LocalKGroup ℝ) (f : Frame G.component), f ∈ G.frames →
    ∃ (K : KSpace) (h : K.family = G.toMultipleGroup),
      K.Ordinary ∧ (h ▸ K.frame : Frame G.component) = f) ∧
  ∀ K : KSpace, K.Ordinary → K.family.IsK

/-- The twisted coordinate laws, indexing and ordinary specialization together. -/
def RealKSpaceStatement : Prop := KSpaceCoordinatesStatement ∧ OrdinaryKSpaceStatement

end Langlands.Endoscopy.MW
