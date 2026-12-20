import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection
import Langlands.Endoscopy.SimultaneousTransfer.RowRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {G H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]

/-- The ambient matching equation applies at these lifts in the auxiliary Levi.
This set makes sense even when there is no corresponding source Levi. -/
def AuxiliaryLevi.ambientRows (W : AuxiliaryLevi E B) (N : NormData α θ) : Set (Regular ψ) :=
  {p | ∃ h : p ∈ W.up.regular, W.up.ambient ⟨p, h⟩ ∈ N.rows E}

/-- Density for restriction using only ambient source regularity. -/
def AmbientDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H K J V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (σ : K ≅ K) (ψ : V ≅ V)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (W : AuxiliaryLevi E B)
    (N : NormData α θ), IsConnectedReductive G → FiniteGeometricOuterOrder α →
    Dense (W.ambientRows N)

variable [CharZero F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Source α} {S : Stable E} {T : Stable B} {N : NormData α θ}
  (W : AuxiliaryLevi E B) (A : Factors N D S) (d : D.Converges) (s : S.Converges) (t : T.Converges)
  (P : ∀ δ : N.rows E, N.Representatives E δ.val)

/-- An empty geometric matching sum on the dense set of ambient rows gives
an empty restriction for every choice of rational representatives. -/
theorem Factors.emptyRestriction (lc : StableLocalStatement.{u}) (density : AmbientDensityStatement.{u})
    (coh : T.Coherent) (tor : T.TorusMeasures)
    (empty : ∀ p : W.up.regular, W.up.ambient p ∈ N.rows E → N.locus E (W.up.ambient p) = ∅)
    (b : (S.tests s).Q →ₗ[ℂ] (T.tests t).Q)
    (ev : ∀ (p : W.up.regular) x,
      (T.tests t).eval p.val (b x) = (S.tests s).eval (W.up.ambient p) x) :
    (A.matching d s P).EmptyRestriction b := by
  refine ⟨W.ambientRows N, ?_, ?_⟩
  · intro x hx
    apply Stable.eq_of_dense t lc coh tor
      (density G H K J V α θ φ σ ψ E B W N D.reductive D.finiteOrder)
    intro p hp
    rw [map_zero]
    exact hx p hp
  · rintro p ⟨hp, h⟩
    let q : W.up.regular := ⟨p, hp⟩
    let δ : N.rows E := ⟨W.up.ambient q, h⟩
    refine ⟨δ, 1, fun y => (ev q y).trans (one_mul _).symm, ?_⟩
    have hr : (P δ).reps = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      have hm : r.val ∈ N.locus E (W.up.ambient q) := (P δ).classes.mem ⟨r, hr⟩
      rw [empty q h] at hm
      exact hm
    change A.coeff δ.val (P δ) = 0
    simp only [Factors.coeff, hr, Finset.sum_empty]

/-- Vanishing of the descended auxiliary constant term on every transfer
when the ambient rows on the Levi have no rational matches. -/
theorem Factors.zeroRestriction (lc : StableLocalStatement.{u}) (density : AmbientDensityStatement.{u})
    (coh : S.Coherent) (cohT : T.Coherent) (central : T.CentralMeasures) (tor : T.TorusMeasures)
    (character : W.SameCharacter S T) (measures : W.Measures S T)
    (cov : StableCovarianceStatement.{u}) (classes : StableClassRestrictionStatement.{u})
    (torus : AuxiliaryTorusStatement.{u}) (jac : LeviJacobianStatement.{u})
    (disc : LeviDiscriminantStatement.{u}) (orbit : AuxiliaryOrbitStatement.{u})
    (test : AuxiliaryTestStatement.{u}) (sep : StableSeparationStatement.{u})
    (rows : RowRestrictionStatement.{u,u})
    (empty : ∀ p : W.up.regular, W.up.ambient p ∈ N.rows E → N.locus E (W.up.ambient p) = ∅) :
    ∃ b : (S.tests s).Q →ₗ[ℂ] (T.tests t).Q,
      (∀ f : E.testSpace S.χ, ∃ g : B.testSpace T.χ,
        (∀ y, g.val y = W.constant S f y) ∧ b ((S.tests s).classOf f) = (T.tests t).classOf g) ∧
      (A.matching d s P).EmptyRestriction b ∧
      ∀ U, (A.matching d s P).IsTransfer U → b.comp U = 0 := by
  obtain ⟨b, ⟨ev, formula⟩, _⟩ := StableRestriction.descent W s t coh cohT central character
    measures cov classes torus jac disc orbit test sep
  have z := Factors.emptyRestriction W A d s t P lc density cohT tor empty b ev
  exact ⟨b, formula, z, rows.2 _ _ _ _ b z⟩

end Langlands.Endoscopy.SimultaneousTransfer
