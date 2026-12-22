import Langlands.Endoscopy.Classification.ComponentLate
import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Langlands.Correspondence.OperationCompatibility
import Langlands.Endoscopy.Parameter.WeilDelignePair

/-! # Torus characters in the binary orthogonal case -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind EvenOrthogonal

universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- A split identity torus in the binary matrix model, with a chosen
square root of the discriminant. -/
structure BinaryCoordinate (H : LocalGroup.{g}) where
  d : F.Carrierˣ
  root : F.Carrier
  square : root ^ 2 = d.val
  identify : special 0 d ≃* H.identity.toSubgroup
  chart : F.Carrierˣ ≃* special 0 d
  diagonal : ∀ t, sourceMatrix root (chart t).val = binaryDiagonal t
  inversion : ∀ t, action 0 d (-1) (chart t) = chart t⁻¹

/-- An actual constituent line of the restriction. -/
def LocalGroup.ContainsLine (H : LocalGroup.{g}) (j : H.Irr.{g,r})
    (χ : H.identity.toSubgroup →* ℂˣ) : Prop :=
  ∃ v : H.model j, v ≠ 0 ∧ ∀ t : H.identity.toSubgroup,
    (H.model j).representation t.val v = (χ t : ℂ) • v

abbrev binaryIndex := Index.splitEven (Q := Quadratic (localWeilGroup F)) 1

/-- A rank-one comparison on the identity torus. Either weight can be
used, and the test only needs an eigenvalue at each Weil element. -/
def LocalSystem.BinaryLines (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (e : ReciprocityCandidate F) (ψ : (binaryIndex F).Param) : Prop :=
  let B := L.table none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  ∃ (D : BinaryCoordinate F H) (A : ARep nonarchimedean (localWeilGroup F) 2),
    aClassOf A = ψ.val ∧ ∀ k : (B.packet x).Occ,
      ∃ χ : H.identity.toSubgroup →* ℂˣ, H.ContainsLine ((B.packet x).label k) χ ∧
        ∀ w, (wdCoordinates.{0} 2 (aWeil A.val w).val).HasEigenvalue
          (χ (D.identify (D.chart (reciprocityHom F e w))) : ℂ)

/-- Either compactness of the identity torus or a split Weil comparison
suffices for the character quotient used in the late steps. -/
def BinaryCharactersStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (H : LocalGroup.{g})
    (d : F.Carrierˣ) (s : F.Carrier), s ^ 2 = d.val →
    (special 0 d ≃* H.identity.toSubgroup) → Nonempty (BinaryCoordinate F H)) ∧
  (∀ (H : LocalGroup.{g}), H.AbelianIndexTwo → IsCompact (H.identity : Set H.X) →
    ∀ j : H.Irr.{g,r}, CharacterQuotient H.identity.toSubgroup (H.model j).representation) ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param),
      ((L.table none).group ((binaryIndex F).key ψ)).AbelianIndexTwo →
      L.BinaryLines F e ψ → L.TemperedTests (binaryIndex F) ψ

end Langlands.Endoscopy.Classification
