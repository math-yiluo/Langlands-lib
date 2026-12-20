import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.Endoscopy.Weighted.PairedWeightSpaces
import Langlands.Endoscopy.Weighted.RegularParameter
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Rational.Characters

/-! # Rational character heights in the real Levi flat -/

noncomputable section
universe u v w

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme MeasureTheory
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace LeviHeight

variable {F : Type u} [Field F] {Γ : Type v} [Group Γ]
    {D : BasedDatum} {S : Set D.I} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    (L : LeviCoordinates P.toSplitPinning D S)

/-- Restrict a rational character of the Levi to the specified torus and
extend it to the separable closure in the given lattice coordinates. -/
def restrict : rationalCharacters M →+ D.X :=
  L.weight.symm.toAddEquiv.toAddMonoidHom.comp
    ((characterLattice.baseChange (algebraBaseMap F (SeparableClosure F)) P.torus).comp
      ((rationalCharacters.equivCharacterLattice P.torus).toAddMonoidHom.comp
        (characterRestrict P.inclusion)))

variable (ρ : Γ →* D.datum.Aut) {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Evaluate a fixed central direction on rational characters. -/
def eval : fixedFlat e ρ S →ₗ[ℝ] (rationalCharacters M →+ ℝ) where
  toFun v := (e v.val).toAddMonoidHom.comp ((ratMap D.X).toAddMonoidHom.comp (restrict P L))
  map_add' a b := by ext χ; exact LinearMap.congr_fun (map_add e a.val b.val) _
  map_smul' r a := by ext χ; exact LinearMap.congr_fun (map_smul e r a.val) _

variable (h : Function.Bijective (eval P L ρ e))

/-- Read a height in the full real Levi flat. -/
def lift : (rationalCharacters M →+ ℝ) ≃ₗ[ℝ] fixedFlat e ρ S :=
  (LinearEquiv.ofBijective (eval P L ρ e) h).symm

theorem lift_apply (y : rationalCharacters M →+ ℝ) (χ : rationalCharacters M) :
    e (lift P L ρ e h y).val (ratMap D.X (restrict P L χ)) = y χ :=
  DFunLike.congr_fun ((LinearEquiv.ofBijective (eval P L ρ e) h).apply_symm_apply y) χ

variable [FiniteDimensional ℝ V]

/-- The height projection along the ambient fixed centre. -/
def project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] relativeFlat e ρ S Set.univ :=
  (relativeFlat e ρ S Set.univ).orthogonalProjectionOnto.toLinearMap.comp
    ((fixedFlat e ρ S).subtype.comp (lift P L ρ e h).toLinearMap)

/-- The volume of the projected heights is the Euclidean hull weight in
these same coordinates. -/
theorem weight {I : Type*} [Finite I] (y : I → (rationalCharacters M →+ ℝ)) :
    let U := relativeFlat e ρ S Set.univ
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    arthurWeight volume (fun i => project P L ρ e h (y i)) =
      pairedProjectedWeight U (fun i => (lift P L ρ e h (y i)).val) := by
  rfl

end LeviHeight

/-- Rational characters recover exactly the real cocharacters central in
the Levi and fixed by the given unramified action. -/
def LeviHeightStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) : Prop :=
  IsConnectedReductive M →
    (∀ (σ : Gal(SeparableClosure F/F)) (χ : D.X),
      (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (π.proj σ)).weightEquiv χ)) →
    Function.Bijective (LeviHeight.eval P L ρ e)

end Langlands.Endoscopy.Weighted
