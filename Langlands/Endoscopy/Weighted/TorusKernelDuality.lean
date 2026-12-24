import Langlands.Endoscopy.Weighted.TorusKernelCup
import Langlands.Endoscopy.Weighted.MatchedDualCoordinates

/-! # The logarithmic pairing restricted to a geometric torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusLogCup
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Principal LocalDuality Tate groupCohomology ClassFieldTheory.Local GaloisCohomology.Local
open Multiplicative WeylCup StableOrbit TwistedConjugacy TorusLogarithm
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable (F E K : Type) [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Evaluate tensors over the splitting field and extend the points. -/
def tensorPoints :
    ((unitsRepresentation F E) ⊗[IntegralScalar.{0}] (latticeRepresentation F E T)) →+
      Additive (affinePoints T.toGrp (CommAlgCat.of F K)) :=
  (GaloisPoint.relativeExtend F E K T.toGrp).toAdditive.comp
    (coefficientEvaluation F E T).toAddMonoidHom

variable [FiniteDimensional F E] [IsGalois F E] [IsSepClosure F K]

/-- Restrict the geometric dual point to finite cocharacters. -/
def finitePoint (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (κ : fixedDual (torusAction F K T)) : fixedDual (integralAction (latticeRepresentation F E T)) := by
  let f := cocharacterLattice.towerExtension F E K T
  refine ⟨κ.val.comp f.toMultiplicative, ?_⟩
  intro g x
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom E : (K ≃ₐ[F] K) →* (E ≃ₐ[F] E)) :=
    AlgEquiv.restrictNormalHom_surjective K
  obtain ⟨σ, rfl⟩ := hs g
  have h := cocharacterLattice.towerExtension_galois F E K T hE (σ.restrictNormal E) σ
    (fun a => (σ.restrictNormal_commutes E a).symm) x
  change κ.val (ofAdd (cocharacterLattice.towerExtension F E K T
    (cocharacterLattice.galoisRepresentation F E T (σ.restrictNormal E) x))) = _
  rw [h]
  exact κ.property σ _

variable {F E K T} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W N : Type} [Group W] [CommGroup N] [MulDistribMulAction W N]
  {U V A B R S : Type} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {C : TorusComplex (K ≃ₐ[F] K) U V}
  {Y : TorusComplex W R S} {L : TorusComplex W A B} {p : L.Map (restrict (MonoidHom.id W) Y)}
  {π : W →* (K ≃ₐ[F] K)}

/-- Arithmetic and lattice conditions for comparison on the kernel torus.
    The character on second cohomology is normalized on coefficient cocycles. -/
structure KernelDuality (E : Type) [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
    [FiniteDimensional F E] [IsGalois F E]
    (Q : TorusLogCup (restrict π C) p N)
    (j : KernelTorusMap (affinePoints T.toGrp (CommAlgCat.of F K)) C)
    (q : S →* geometricDual F K T) (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ) where
  split : IsSplitTorus (baseChanged F E T).toGrp
  onto : Function.Surjective ((AlgEquiv.restrictNormalHom E).comp π)
  coeff : unitsRepresentation F E →+ Additive N
  P : PeriodProjection p ((AlgEquiv.restrictNormalHom E).comp π) (latticeRepresentation F E T)
  exponential : ∀ s x, periodExp ((P.log s).toAdd x) =
    (q (p.f₁ s) (ofAdd (cocharacterLattice.towerExtension F E K T x)) : ℂ)
  evaluation : KernelEvaluation Q j P coeff (tensorPoints F E K T)
  invariant : InflationInvariant ((AlgEquiv.restrictNormalHom E).comp π) coeff
    (finiteInvariant F E K) phase

namespace KernelDuality
variable {Q : TorusLogCup (restrict π C) p N}
  {j : KernelTorusMap (affinePoints T.toGrp (CommAlgCat.of F K)) C}
  {q : S →* geometricDual F K T} {phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ}
  (H : KernelDuality E Q j q phase) (hT : IsTorus T.toGrp)
  (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

include H in
/-- On every geometric class, the logarithmic character equals the positive
    Tate pairing at the projected dual point. -/
theorem character {y : (W → R) × S} (hy : Y.IsCycle y)
    (κ : fixedDual (torusAction F K T)) (hk : κ.val = q y.2) :
    j.character (onCycles π (Q.pairing h₀ h₁ phase)) hy = descendedTate F K T hT κ := by
  obtain ⟨e, he, _⟩ := torusSplitting F E K T hT H.split
  apply MonoidHom.ext
  intro r
  obtain ⟨v, rfl⟩ := e.surjective r
  obtain ⟨v, rfl⟩ := ofAdd.surjective v
  induction v using H1_induction_on with
  | h z =>
    obtain ⟨c, hl, hc, hr⟩ := he z
    let χ := finitePoint F E K T H.split κ
    have hexp : ∀ s, p.f₁ s = y.2 → ∀ x, periodExp ((H.P.log s).toAdd x) =
        (χ.val (ofAdd x) : ℂ) := by
      intro s hs x
      rw [H.exponential, hs, ← hk]
      rfl
    obtain ⟨b, hb, hval⟩ := H.evaluation.hasCupValue H.invariant H.onto h₀ h₁ hy χ hexp z c hl
      (fun w => hc (π w))
    symm
    apply (descendedTate_eq_iff F K T hT κ _ _).mpr
    refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, H.split, e, he, χ, fun _ => rfl, b, hb, z, rfl, ?_⟩
    rw [hr]
    exact hval

include H in
/-- Adjointness on the kernel torus with the canonical local pairing. -/
theorem natural [TopologicalSpace W] (a : torusActions W (geometricDual F K T))
    (fixed : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K T))
    (he : ∀ w v, q (Y.act₁ w v) = a w (q v)) (hd : ∀ u, q (Y.d u) = 1) :
    TorusComplex.Natural j.classMap
      (TorusComplex.projection (B' := geometricDual F K T) Y a q he hd)
      (tateClassPairing F K T hT a fixed) (onCycles π (Q.pairing h₀ h₁ phase)) := by
  intro x y hx hy
  have hz := (TorusComplex.projection (B' := geometricDual F K T) Y a q he hd).cycle hy
  unfold tateClassPairing
  rw [ClassPairing.pair_cycle fixed _ hx hz,
    ← H.character hT h₀ h₁ hy (ClassPairing.dualPoint fixed hz) rfl]
  exact j.character_class _ hy ⟨x.1, hx.2.1⟩ hx.1

end KernelDuality
end Langlands.Endoscopy.Weighted.TorusLogCup
