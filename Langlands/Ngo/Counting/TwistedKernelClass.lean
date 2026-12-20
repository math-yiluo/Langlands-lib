import Langlands.Ngo.Counting.GeometricLocalH1
import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.Ngo.Counting.TwistedClass
import Langlands.Ngo.Counting.FixedMass

/-! # Kernel classes of twisted objects in the local count -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality

open GroupoidCardinality

universe u v w r

/-- The class on a twisted action groupoid takes values in a specified
subset of cohomology and cuts out the subcategories of individual twists. -/
def KernelClassesOnCosets {A : Type u} [CommGroup A] {P : Type v} [CommGroup P]
    (s : P ≃* P) (a : A ≃* CommGroup.torsion (TwistCoinvariants s)) (Q : A → Prop)
    {T G : Type w} [CommGroup T] [Group G] (κ : T →* P) (t : T →* G)
    (ρ : G ≃* G) (U : Subgroup G) (X : Type r) [MulAction P X]
    (τ : X ≃ X) (hτ : ∀ p m, τ (p • m) = s p • τ m) (D : X → G ⧸ U) : Prop :=
  (∀ (x : TwistedGroupoid s τ hτ) z g, κ z = x.back.twist → D x.back.point = QuotientGroup.mk g →
    g⁻¹ * t z * ρ g ∈ U) ∧
  ∃ cl : Weight (TwistedGroupoid s τ hτ) (Subtype Q),
    (∀ x, (a (cl.val x).val).val = GroupTheory.twistClass s x.back.twist) ∧
    ∀ (c : A) p, (a c).val = GroupTheory.twistClass s p →
      ∀ x, (cl.val x).val = c ↔ Counting.twistClass s τ hτ p x

set_option maxHeartbeats 2200000 in
/-- The class of each twisted object lies in the kernel of change of group.
Only the equivariant map into the ambient coset space is needed here. -/
def TwistedKernelClassStatement : Prop :=
  ∀ {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [ValuativeRel F]
    [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K])) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (e : CompletedField F ≃ₐ[F] LaurentSeries K) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let E := LaurentSeries K
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    ∀ (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_hT : IsTorus T.toGrp)
        (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
        let κ := geometricTwistClass b hb M hM
        let φ := κ.comp (rationalTransport T.toGrp e).toMonoidHom
        ∀ j, IsCompletedPointMap F T.toGrp j →
          ∀ s, ActsOnGeometricTwists b hb M hM τ s →
            ∀ a, IsFrobeniusComparison (separableInertia F) Fr j s φ a →
              ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
                [LocallyOfFiniteType G.X.hom] (f : T.toGrp ⟶ G)
                (N : IntegralModel ↥𝒪[F] F G) [GeometricallyConnected N.group.X.hom],
                N.IsSmooth →
                let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f)
                let ρ := rationalConjugate F E G τ
                let U := (N.baseChangeValued E).integralPoints
                let Q := fun c => (schemeH1Map F (SeparableClosure F) f c).val =
                  neutral Gal(SeparableClosure F/F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
                ∀ (X : Type r) [MulAction (geometricTwists b hb M hM) X]
                  (δ : X ≃ X) (hδ : ∀ p m, δ (p • m) = s p • δ m),
                  (∀ m : X, ∃ n : ℕ, 0 < n ∧ (δ : X → X)^[n] m = m) →
                  (∀ (m : X) (p : geometricTwists b hb M hM), p • m = m → IsOfFinOrder p) →
                  ∀ D : X → rationalPoints (baseChanged F E G) ⧸ U,
                    (∀ z m, D (κ z • m) = t z • D m) →
                    (∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g)) →
                    KernelClassesOnCosets s a Q κ t ρ U X δ hδ D

end Langlands.Ngo.Counting
