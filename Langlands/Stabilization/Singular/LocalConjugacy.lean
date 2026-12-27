import Langlands.Stabilization.Geometric.Descent.StableConjugacy
import Langlands.Endoscopy.StableOrbit.NormalizedFamily

/-! # Rational classes of the geometric conjugation action -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open TwistedElliptic (Geom Gal geometricPoint)
open Geometric.Descent Endoscopy.StableOrbit
set_option autoImplicit false

/-- Geometric points with the conjugation action. -/
structure ConjugationSpace {F : Type} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) where
  val : Geom G

section
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

instance : MulAction (Geom G) (ConjugationSpace G) where
  smul g z := ⟨g * z.val * g⁻¹⟩
  one_smul z := by change ConjugationSpace.mk (1 * z.val * 1⁻¹) = z; simp
  mul_smul g h z := by
    change ConjugationSpace.mk (g * h * z.val * (g * h)⁻¹) =
      ConjugationSpace.mk (g * (h * z.val * h⁻¹) * g⁻¹)
    simp only [mul_inv_rev, mul_assoc]

instance : MulAction (Gal F) (ConjugationSpace G) where
  smul σ z := ⟨σ • z.val⟩
  one_smul z := congrArg ConjugationSpace.mk (one_smul (Gal F) z.val)
  mul_smul σ τ z := congrArg ConjugationSpace.mk (mul_smul σ τ z.val)

instance : SMulDistribClass (Gal F) (Geom G) (ConjugationSpace G) where
  smul_distrib_smul σ g z := congrArg ConjugationSpace.mk (show
    σ • (g * z.val * g⁻¹) = (σ • g) * (σ • z.val) * (σ • g)⁻¹ by
      rw [smul_mul', smul_mul', smul_inv'])
end

/-- The fixed base point in the geometric group. -/
def conjugationBase {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : rationalPoints G) : MulAction.fixedPoints (Gal F) (ConjugationSpace G) :=
  ⟨⟨geometricPoint x⟩, fun σ => congrArg ConjugationSpace.mk (conjugate_geometricPoint σ x)⟩

/-- Identification of the stabilizer and of the rational orbits, including
compatibility with each transporter and reductivity of every centralizer. -/
def LocalConjugacyStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (x : rationalPoints G),
    IsConnectedReductive (fullCentralizer hG x).group →
    let b := conjugationBase x
    let I := fullCentralizer hG x
    Subgroup.center (Geom G) ≤ isotropy (Geom G) b ∧
    (∀ g : Geom G, IsLocallyConstant (fun σ : Gal F => σ • g)) ∧
    (∃ e : isotropy (Geom G) b ≃* Geom I.group,
        (∀ z, geomMap I.hom (e z) = z.val) ∧
        (∀ (σ : Gal F) (z : isotropy (Geom G) b), e (σ • z) = σ • e z)) ∧
    ∃ y : RationalClasses (Geom G) b → rationalPoints G,
      (∀ c, StableConjugate hG x (y c) ∧ IsConnectedReductive (fullCentralizer hG (y c)).group) ∧
      (∀ z, StableConjugate hG x z → ∃! c, IsConj z (y c)) ∧
      ∀ (g : Transporter (Geom G) b) (z : rationalPoints G),
        geometricPoint z = g.val * geometricPoint x * g.val⁻¹ →
        IsConj z (y (rationalClass (Geom G) b g))

end Langlands.Stabilization.Singular
