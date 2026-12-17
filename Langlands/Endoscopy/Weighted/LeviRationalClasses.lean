import Langlands.Endoscopy.StableOrbit
import Langlands.GroupScheme.Dynamic.Basic
import Langlands.GroupScheme.Reductive.Basic

/-! # Rational classes in the stable orbit of a Levi element -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisCocycle StableOrbit TwistedConjugacy

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
  {M : GroupScheme (Spec (CommRingCat.of k))}

/-- Points of the Levi centralizing the ground-field cocharacter `χ`. -/
abbrev leviPoints (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M) :
    Subgroup (M.affinePoints (CommAlgCat.of k L)) :=
  (Dynamic.centralizer χ).carrier (cover k L)

/-- Coefficient automorphisms restrict to the Levi by functoriality. -/
@[instance_reducible] def leviGaloisAction (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M) :
    MulDistribMulAction (L ≃ₐ[k] L) (leviPoints L χ) where
  smul σ r := ⟨σ • r.val, (Dynamic.centralizer χ).comp_mem (arrow k L σ) r.property⟩
  one_smul r := Subtype.ext (one_smul (L ≃ₐ[k] L) r.val)
  mul_smul σ τ r := Subtype.ext (mul_smul σ τ r.val)
  smul_one σ := Subtype.ext (show σ • (1 : M.affinePoints (CommAlgCat.of k L)) = 1 from smul_one σ)
  smul_mul σ r s := Subtype.ext (smul_mul' σ r.val s.val)

variable (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M)
  {X : Type v} [MulAction (L ≃ₐ[k] L) X] [MulAction (M.affinePoints (CommAlgCat.of k L)) X]
  (x : MulAction.fixedPoints (L ≃ₐ[k] L) X)

/-- Send the rational class of a point of the Levi orbit to the rational
class of the same point in the ambient orbit. -/
def leviClassMap :
    letI := leviGaloisAction L χ
    RationalClasses (leviPoints L χ) x → RationalClasses (M.affinePoints (CommAlgCat.of k L)) x := by
  letI := leviGaloisAction L χ
  refine Quotient.map (fun p => ⟨p.val, ?_, p.property.2⟩) ?_
  · obtain ⟨r, hr⟩ := p.property.1
    exact ⟨r.val, hr⟩
  · rintro p q ⟨a, ha⟩
    exact ⟨⟨a.val.val, fun σ => congrArg Subtype.val (a.property σ)⟩, ha⟩

/-- For a stable orbit whose geometric stabilizer is contained in the Levi,
the inclusion of rational classes is bijective. -/
def LeviRationalClassesStatement : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [IsGalois k L]
    (M : GroupScheme (Spec (CommRingCat.of k))), IsConnectedReductive M →
    ∀ (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M)
      (X : Type v) [MulAction (L ≃ₐ[k] L) X] [MulAction (M.affinePoints (CommAlgCat.of k L)) X]
      [SMulDistribClass (L ≃ₐ[k] L) (M.affinePoints (CommAlgCat.of k L)) X]
      (x : MulAction.fixedPoints (L ≃ₐ[k] L) X),
      isotropy (M.affinePoints (CommAlgCat.of k L)) x ≤ leviPoints L χ →
      Function.Bijective (leviClassMap L χ x)

end Langlands.Endoscopy.Weighted
