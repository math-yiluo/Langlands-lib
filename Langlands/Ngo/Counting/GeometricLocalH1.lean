import Langlands.Ngo.Counting.GeometricPicardProjection
import Langlands.Ngo.Counting.PeriodicActionH1
import Langlands.Ngo.Counting.LaurentPicard
import Langlands.Ngo.Counting.CompletedPicard
import Langlands.GaloisCohomology.FiniteField.GeometricEvaluation

/-! # Local torus cohomology and the geometric Picard group -/

noncomputable section

namespace Langlands.Ngo.Counting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion

universe u v w r

/-- On the residue side, evaluate a cocycle at geometric Frobenius. On the
local side, first trivialize inertia and then evaluate at a lift. -/
def IdentifiesLocalH1 (k : Type u) [Field k] [Finite k]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (Fr : Γ)
    {A : Type v} [CommGroup A] [MulDistribMulAction Γ A] {R : Type w} [CommGroup R]
    (j : fixedGroup I A →* R) {P : Type r} [CommGroup P] (s : P ≃* P) (φ : R →* P) : Prop :=
  let Δ := Gal(AlgebraicClosure k/k)
  let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  ∃ a : MulDistribMulAction Δ P, ExtendsPeriodicAction frob s a ∧
    letI := a
    ∃ c : LocallyConstantH1 Δ P ≃* CommGroup.torsion (TwistCoinvariants s),
      EvaluatesPeriodicH1 frob s c ∧
      ∃! h : LocallyConstantH1 Γ A ≃* LocallyConstantH1 Δ P,
        IsFrobeniusComparison I Fr j s φ (h.trans c)

set_option maxHeartbeats 1200000 in
/-- The coefficient and disc identifications are fixed before quantifying
over tori and their connected smooth models. -/
def GeometricLocalH1At (k : Type u) [Field k] [Finite k]
    {K F : Type u} [Field K] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel (LaurentSeries K)]
    [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]))
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (e : CompletedField F ≃ₐ[F] LaurentSeries K)
    (Fr : Gal(SeparableClosure F/F)) (τ : LaurentSeries K ≃ₐ[F] LaurentSeries K) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
    let A := affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))
    let I := separableInertia F
    let φ := (geometricTwistClass b hb M hM).comp (rationalTransport T.toGrp e).toMonoidHom
    TrivialOnInertia I A ∧
    ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F (CompletedField F) T.toGrp)) (s :
        geometricTwists b hb M hM ≃* geometricTwists b hb M hM),
      IsCompletedPointMap F T.toGrp j ∧ ActsOnGeometricTwists b hb M hM τ s ∧
      IdentifiesLocalH1 k I Fr j s φ

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

set_option maxHeartbeats 1000000 in
/-- The local comparison of Ngô 8.2.4 in Laurent coordinates, on
locally constant first cohomology with values in geometric framed twists. -/
def GeometricLocalH1Statement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K],
    let F := LaurentSeries k
    let L := CompletedField F
    let E := LaurentSeries K
    let b := (laurentDiscIso K).hom
    ∃ (hb : Spec.algebraMap (PowerSeries K) E ≫ b = Spec.algebraMap ↥𝒪[E] E)
      (e : L ≃ₐ[F] E),
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
      ∀ (Fr : Gal(SeparableClosure F/F)),
        LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F] →
        let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
        ∃ τ : E ≃ₐ[F] E, (∀ z, e (σ z) = τ (e z)) ∧
          (∀ z n, (τ z).coeff n = Galois.FiniteField.geometric k K (z.coeff n)) ∧
          GeometricLocalH1At k b hb e Fr τ

end Langlands.Ngo.Counting
