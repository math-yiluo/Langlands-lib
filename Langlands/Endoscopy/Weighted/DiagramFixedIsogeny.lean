import Langlands.Endoscopy.Weighted.DiagramGeometricQuotient
import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # The fixed-to-quotient isogeny and its inverse on Lie algebras -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

variable {F : Type u} [Field F] {T U W : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The norm on the original torus, written additively in the category
of commutative group schemes. -/
def diagramTorusNorm (α : Aut T.toGrp) (n : ℕ) : T ⟶ T :=
  ∑ i ∈ Finset.range n, (Additive.ofMul (α ^ i).asIso.hom : T ⟶ T)

/-- The norm as an integral multiple of the inverse, and the actual
inverse on rational dual-number Lie algebras. -/
structure DiagramNormInverse [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]
    [IsAffineHom W.toGrp.X.hom] (α : Aut T.toGrp) (n : ℕ) (w : W.toGrp ⟶ T.toGrp)
    (q : T.toGrp ⟶ U.toGrp) where
  isogeny : IsCentralIsogeny (w ≫ q)
  r : U.toGrp ⟶ W.toGrp
  norm : q ≫ r ≫ w = CommGroupScheme.groupHom (diagramTorusNorm α n)
  left : (w ≫ q) ≫ r = CommGroupScheme.groupHom (n • 𝟙 W)
  right : r ≫ w ≫ q = CommGroupScheme.groupHom (n • 𝟙 U)
  j : Additive (lieKernel U.toGrp F) ≃ₗ[F] Additive (lieKernel W.toGrp F)
  forward : j.symm.toLinearMap = Lie.targetMapLinear (w ≫ q) F
  inverse : ∀ Y, (n : F) • j Y = Lie.targetMapLinear r F Y
  average : ∀ X, (n : F) • Lie.targetMapLinear w F (j (Lie.targetMapLinear q F X)) =
    ∑ i ∈ Finset.range n, Lie.targetMapLinear (α ^ i).asIso.hom F X

/-- The composition of the neutral fixed inclusion with the quotient
is an isogeny whose inverse on the Lie algebra is normalized by the period. -/
def DiagramFixedIsogenyStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {T U W : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom] [IsAffineHom W.toGrp.X.hom],
    IsTorus T.toGrp → IsTorus U.toGrp → IsTorus W.toGrp →
    ∀ (α : Aut T.toGrp) (n : ℕ), 0 < n → α ^ n = 1 →
    ∀ (w : W.toGrp ⟶ T.toGrp) (q : T.toGrp ⟶ U.toGrp),
    IsConnectedFixed α w →
    IsDiagramQuotient (SeparableClosure F) α
      (affinePointsTarget T.toGrp q (CommAlgCat.of F (SeparableClosure F))) →
    Nonempty (DiagramNormInverse α n w q)

end Langlands.Endoscopy.Weighted
