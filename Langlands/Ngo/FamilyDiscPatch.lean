import Langlands.Ngo.FamilyDisc
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.GroupScheme.TorsorCartierPatch
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.FieldTheory.Perfect

/-! # Beauville–Laszlo diagrams at a finite set of closed points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme GroupScheme.Loop Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (x : X.left)

/-- The scalar structure on the residue field from the structure map of the curve. -/
abbrev scalars : Algebra k (X.left.residueField x) :=
  (Spec.preimage (X.left.fromSpecResidueField x ≫ X.hom)).hom.toAlgebra

abbrev residueMap : Spec (X.left.residueField x) ⟶ Spec (CommRingCat.of k) :=
  letI := scalars X x
  fieldMap (k := k) (X.left.residueField x)

lemma residueMap_eq : X.left.fromSpecResidueField x ≫ X.hom = residueMap X x := by
  unfold residueMap fieldMap scalars
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

/-- A coordinate over the residue field centred at the canonical point. -/
structure Coordinate where
  disc : FormalDisc X (residueMap X x)
  centre : disc.point = X.left.fromSpecResidueField x

lemma coordinate_nonempty [SmoothOfRelativeDimension 1 X.hom] : Nonempty (Coordinate X x) := by
  obtain ⟨δ, h⟩ := smoothCurveFormalDisc k X (X.left.residueField x) (residueMap X x)
    (X.left.fromSpecResidueField x) (residueMap_eq X x)
  exact ⟨⟨δ, h⟩⟩

variable (R : CommAlgCat.{u} k)

/-- Coefficients of the disc at a point for a test algebra `R`. -/
abbrev atPoint : CommAlgCat.{u} (X.left.residueField x) :=
  letI := scalars X x
  coeff (X.left.residueField x) R

abbrev whole := (discSpec (atPoint X x R)).left
abbrev punctured := (puncturedSpec (atPoint X x R)).left

/-- Map from one power series disc into the family. -/
def discMap (δ : Coordinate X x) : whole X x R ⟶ curve X R :=
  letI := scalars X x
  toFamily (K := X.left.residueField x) R δ.disc

variable (s : Finset X.left)

/-- The union of the marked closed points. -/
def marks (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) : TopologicalSpace.Closeds X.left :=
  ⟨s, by
    have e : (s : Set X.left) = ⋃ x : s, ({x.val} : Set X.left) := by ext; simp
    rw [e]
    exact isClosed_iUnion_of_finite hs⟩

/-- Pull back the reduced union of the points to the family. -/
def ideal (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) : (curve X R).IdealSheafData :=
  (Scheme.IdealSheafData.vanishingIdeal (marks X s hs)).comap (family X (test R)).hom

/-- The complement of the marked fibres. -/
def away (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) : Over (curve X R) :=
  Over.mk ((family X (test R)).hom ⁻¹ᵁ (marks X s hs).compl).ι

/-- The disjoint union of the power series discs over the family. -/
def discs (δ : ∀ x : s, Coordinate X x) : Over (curve X R) :=
  Over.mk (Sigma.desc (fun x : s => discMap X x R (δ x)))

/-- The componentwise inclusion of the Laurent series punctures. -/
def inclusion : (∐ fun x : s => punctured X x R) ⟶ (∐ fun x : s => whole X x R) :=
  Sigma.desc (fun x : s => (puncture (atPoint X x R)).left ≫ Sigma.ι (fun y : s => whole X y R) x)

@[reassoc (attr := simp)] lemma ι_inclusion (x : s) :
    Sigma.ι (fun y : s => punctured X y R) x ≫ inclusion X R s =
      (puncture (atPoint X x R)).left ≫ Sigma.ι (fun y : s => whole X y R) x :=
  Sigma.ι_comp_desc _ _

@[reassoc (attr := simp)] lemma ι_discs (δ : ∀ x : s, Coordinate X x) (x : s) :
    Sigma.ι (fun y : s => whole X y R) x ≫ (discs X R s δ).hom = discMap X x R (δ x) :=
  Sigma.ι_comp_desc _ _

/-- The disjoint union of the punctured discs over the family. -/
def punctures (δ : ∀ x : s, Coordinate X x) : Over (curve X R) :=
  Over.mk (inclusion X R s ≫ (discs X R s δ).hom)

/-- Inclusion in the disjoint union of discs as an arrow over the family. -/
def intoDiscs (δ : ∀ x : s, Coordinate X x) : punctures X R s δ ⟶ discs X R s δ :=
  Over.homMk (inclusion X R s) rfl

/-- The formal discs and punctures for any affine test form a Cartier patch. -/
def CartierDiagramStatement : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (R : CommAlgCat.{u} k) (s : Finset X.left)
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) (δ : ∀ x : s, Coordinate X x),
    ∃ i : punctures X R s δ ⟶ away X R s hs,
      FppfTorsor.IsCartierPatch (ideal X R s hs) i (intoDiscs X R s δ)

end Langlands.Ngo.FamilyDisc
