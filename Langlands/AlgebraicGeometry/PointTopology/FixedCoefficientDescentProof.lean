import Langlands.AlgebraicGeometry.PointTopology.FixedCoefficientDescent
import Langlands.AlgebraicGeometry.PointTopology.SchemeSeparatedCoefficientProofs
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent

/-! # Detecting fixed points and extension of points on affine charts -/

namespace Langlands.AlgebraicGeometry.PointTopology

open CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme.IntegralModel

universe u v

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] {X : Over (Spec (CommRingCat.of R))}

/-- Two successive coefficient changes act by the composite. -/
theorem RingPoint.changeRing_comp {E : Type u} [CommRing E] [Algebra R E]
    (f : S →ₐ[R] T) (j : T →ₐ[R] E) (p : RingPoint R X S) :
    (p.changeRing f).changeRing j = p.changeRing (j.comp f) := by
  rw [RingPoint.changeRing, RingPoint.changeRing, RingPoint.changeRing,
    ringTestMap_comp]
  exact (Category.assoc (ringTestMap R j) (ringTestMap R f) (show ringTest R S ⟶ X from p)).symm

private theorem change_open (f : S →ₐ[R] T) (U : X.left.Opens)
    (q : RingPoint R (openOver R X U) S) :
    (openPointMap R X S U q).changeRing f = openPointMap R X T U (q.changeRing f) :=
  (Category.assoc _ _ _).symm

private theorem fixed_iff [IsLocalRing T] (f : S →ₐ[R] T) (hf : Function.Injective f)
    {ι : Type v} (σ : ι → T →ₐ[R] T) (hσ : ∀ z, z ∈ Set.range f ↔ ∀ i, σ i z = z)
    (p : RingPoint R X T) : p ∈ Set.range (RingPoint.changeRing f) ↔
        ∀ i, p.changeRing (σ i) = p := by
  constructor
  · rintro ⟨q, rfl⟩ i
    have h : (σ i).comp f = f := AlgHom.ext fun z => (hσ (f z)).mp ⟨z, rfl⟩ i
    rw [RingPoint.changeRing_comp, h]
  obtain ⟨U, q, rfl⟩ := exists_affineOpenPoint R X T p
  intro h
  have : IsAffine U.val := U.property
  let V := openOver R X U.val
  have hq (i) : q.changeRing (σ i) = q := by
    apply openPointMap_injective R X T U.val
    rw [← change_open, h]
  have hr (a : AffineCoordinateRing R V) : affineSchemePointEquiv R V T q a ∈ f.range := by
    apply (hσ _).mpr
    intro i
    have he := congrArg (affineSchemePointEquiv R V T) (hq i)
    rw [affineSchemePointEquiv_changeRing] at he
    exact congrArg (fun z => z a) he
  refine ⟨openPointMap R X S U.val (affinePointLift V f hf q hr), ?_⟩
  rw [change_open, affinePointLift_changeRing]

/-- Descend a fixed point on one affine chart. For the square, uniqueness
of the upper extension makes it fixed and hence allows descent. -/
theorem fixedCoefficientDescent : FixedCoefficientDescentStatement.{u,v} := by
  intro R S T _ _ _ _ _ _ f hf ι σ hσ X
  refine ⟨fixed_iff f hf σ hσ, ?_⟩
  intro _ _ F E _ _ _ _ _ a b j hb hj hs τ ht hjτ p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.changeRing f, by rw [RingPoint.changeRing_comp, RingPoint.changeRing_comp, hs]⟩
  rintro ⟨q, hq⟩
  have hfix (i) : q.changeRing (σ i) = q := by
    apply schemeSeparatedCoefficientInjectivity_proof R T E X b hb
    rw [RingPoint.changeRing_comp, ← ht, ← RingPoint.changeRing_comp, hq,
      RingPoint.changeRing_comp, hjτ]
  obtain ⟨z, rfl⟩ := (fixed_iff f hf σ hσ q).mpr hfix
  refine ⟨z, schemeSeparatedCoefficientInjectivity_proof R F E X j hj ?_⟩
  rw [RingPoint.changeRing_comp, ← hs, ← RingPoint.changeRing_comp, hq]

end Langlands.AlgebraicGeometry.PointTopology
