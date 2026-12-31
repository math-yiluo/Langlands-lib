import Langlands.Endoscopy.Transfer.UnitLemma.Reference

/-! # The type 3 correction on a geometric relative factor

`TypeThreeStatement` ranges over geometric data with the
torus correspondence. Its reference hypothesis uses the terms for that
same datum, while the correction itself is defined on root products.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical TwistedTransferFactor TransferFactor
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Product of χ(2) on the doubled terms in the MW product. -/
def typeThreeChange {F : Type u} [Field F] [CharZero F] (r : RootProduct F) : ℂˣ :=
  Units.mk0 (Weighted.typeThreeCorrection (fun i => weightedTerm (r.term i))) (by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    let _ : CharZero (r.term i).K :=
      ⟨fun _ _ h => Nat.cast_injective (R := F) <|
        (algebraMap F (r.term i).K).injective (by simpa only [map_natCast] using h)⟩
    exact Weighted.RootFactor.correction_ne_zero _)

/-- The correction is a sign on geometric products. At an integral reference
match it is trivial. The last equivalence measures the change required in the
first factor to keep the same prime relative product with the third term fixed. -/
def TypeThreeStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F],
    (∀ r : RootProduct F,
      Weighted.correctedDeltaII (fun i => weightedTerm (r.term i)) (fun i => (r.term i).norm.val) =
        (↑(r.deltaII / typeThreeChange r) : ℂ)) ∧
    (∀ (R : RestrictedRoots F) {χ : R.X → R.Kˣ → ℂˣ} (hχ : IsChiDatum R.ρ R.R χ),
      typeThreeChange (RestrictedRoots.product (D := R) hχ) ^ 2 = 1) ∧
    ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    2 < ringChar (LocalField.ResidueField F) →
    ∀ (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (U : SourceLevel D) (V : AuxiliaryLevel S)
    (K : SourceHyperspecial U) (L : TargetHyperspecial V)
    (M : GeometricDatum N E) (X : M.Terms) (o : N.Pairs E),
    Reference K L X o →
    let P := X.relativeTerms
    let C := fun x => typeThreeChange (P.data.roots x)
    C o = 1 ∧ ∀ b, IsAbsolute P .prime b → ∀ (i : N.Pairs E → ℂˣ) (x : N.Pairs E),
      (b x / b o = ((i x / i o) * P.III x o)⁻¹ * ((P.II x / C x) / (P.II o / C o)) ↔
        i x / i o = ((P.splitting x).value / (P.splitting o).value) / C x)

end Langlands.Endoscopy.Transfer.UnitLemma
