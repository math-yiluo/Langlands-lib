import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Lie.SemisimpleElement

/-! # Semisimple parts and elliptic orbital classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {F : Type u} [Field F] [CharZero F] (C : Component F)

/-- Geometric semisimplicity in all finite dimensional algebraic representations. -/
def Component.Semisimple (x : C.points) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation C.G (Fin n)),
    Lie.IsGeometricallySemisimpleMatrix (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F)

/-- Unipotence in all finite dimensional algebraic representations. -/
def Component.Unipotent (x : C.points) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation C.G (Fin n)),
    IsNilpotent ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1)

/-- The semisimple part in the multiplicative Jordan decomposition. -/
def Component.HasSemisimplePart (x s : C.points) : Prop :=
  C.Semisimple s ∧ ∃ u, C.Unipotent u ∧ Commute s u ∧ x = s * u

/-- Strong regularity uses the full centralizer. -/
def Component.StronglyRegular (s : C.points) : Prop :=
  C.Semisimple s ∧ IsTorus (Descent.fullCentralizer C.reductive s).group

/-- Ellipticity of a semisimple point uses the neutral centralizer. -/
def Component.Elliptic (s : C.points) : Prop :=
  C.Semisimple s ∧ ∃ (A : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : A.toGrp ⟶ identityComponent (Descent.fullCentralizer C.reductive s).group),
    IsSplitComponent i ∧ IsSplitComponent (i ≫ Descent.neutralι C.reductive s)

/-- Geometric conjugacy using the isomorphisms of the frame, including across
distinct components. -/
def MultipleGroup.GeometricallyConjugate (G : MultipleGroup F) {i j : G.Index}
    (x : (G.component i).points) (y : (G.component j).points) : Prop :=
  let a : barSpec F ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk (barSpec F).hom
  ∀ f ∈ G.frames, IsConj (a ≫ x) ((f.ψ i j).toFun (𝟙 _) (a ≫ y))

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-- Boundedness is membership in some compact subgroup at each omitted place. -/
def GlobalKGroup.BoundedOutside (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) (x : (G.component i).points) : Prop :=
  ∀ v ∉ V,
    let C := (G.localGroup v).component ((G.localization v).index i)
    letI := C.pointTopology
    ∃ K : Subgroup C.points, IsCompact (K : Set C.points) ∧
      ((G.localization v).component i).onPoints x ∈ K

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G) {V : Finset (Place F)}
    (H : ∀ j : G.Indices V, Subgroup (G.ComponentPoints V j))

/-- The full inverse image of an orbit modulo the common central torus,
with conjugators in the given subgroup. -/
def orbit (j : G.Indices V) (x : G.ComponentPoints V j) : Set (G.Points V) :=
  {p | ∃ (z : Z.Points V) (h : H j),
    p = ⟨j, Z.embedAt V j z * MulAut.conj (h : G.ComponentPoints V j) x⟩}

/-- A class is its underlying set, without a distinguished lift or Haar measure. -/
def Classes : Set (Set (G.Points V)) :=
  {c | ∃ (j : G.Indices V) (x : H j), c = Z.orbit H j x}

variable {Z H}

/-- Classes with a semisimple representative whose central stabilizer is in
the kernel of the prescribed character. -/
def Character.semisimpleClasses (ζ : Z.Character)
    (H : ∀ j : G.Indices V, Subgroup (G.ComponentPoints V j)) : Set (Set (G.Points V)) :=
  {c | ∃ (j : G.Indices V) (s : H j), c = Z.orbit H j s ∧
    (∀ v : V, ((G.localGroup v.val).component (j v)).Semisimple (s.val v)) ∧
    ∀ z : Z.Points V, (∃ h : H j, Z.embedAt V j z * s.val =
        MulAut.conj (h : G.ComponentPoints V j) s.val) → ζ.onPlaces V z = 1}

/-- The semisimple class of an orbit, calculated on a lift. -/
def HasSemisimpleClass (Z : GlobalCentralTorus G)
    (H : ∀ j : G.Indices V, Subgroup (G.ComponentPoints V j))
    (c d : Set (G.Points V)) : Prop :=
  ∃ (j : G.Indices V) (x s : H j), c = Z.orbit H j x ∧ d = Z.orbit H j s ∧
    ∀ v : V, ((G.localGroup v.val).component (j v)).HasSemisimplePart (x.val v) (s.val v)

/-- The identity class of the quotient in any component. -/
def IsIdentityClass (Z : GlobalCentralTorus G)
    (H : ∀ j : G.Indices V, Subgroup (G.ComponentPoints V j))
    (c : Set (G.Points V)) : Prop :=
  ∃ j, c = Z.orbit H j 1

/-- The three conditions on a rational representative in the definition of
the discrete elliptic set in §2. -/
def IsGlobalElliptic (G : GlobalKGroup F) (V : Finset (Place F))
    (c : Set (G.Points V)) : Prop :=
  ∃ (i : G.Index) (x s : (G.component i).points),
    (G.component i).HasSemisimplePart x s ∧ (G.component i).Elliptic s ∧
      (⟨G.indices V i, G.rationalAt V i x⟩ : G.Points V) ∈ c ∧ G.BoundedOutside V i x

end GlobalCentralTorus

end Langlands.Stabilization.Geometric
