import Langlands.Endoscopy.LieTrace.TorusPair
import Langlands.Endoscopy.LieTrace.TraceCoefficient

/-! # Simultaneous chart comparison of the kernel and a finite geometric sum -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology
universe u v w

/-- One pair of group tests realizes the kernel comparison and all the torus comparisons.
Arbitrary truncations and geometric weights may be chosen after scaling. -/
def TraceFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization),
    ∃ e, IsTraceChart N e ∧
    ∀ {I : Type v} [Fintype I] (x : I → Space G) (hx : ∀ i, Regular G (x i))
      (U : ∀ i, Set (Cartan G (x i))), (∀ i, U i ∈ 𝓝 0) →
    ∀ f g : SchwartzBruhat (Space G), ∀ V ∈ 𝓝 (0 : F), ∃ s : Fˣ, (s : F) ∈ V ∧
    ∃ φ χ : SchwartzBruhat (rationalPoints G), ChartExtension e s f φ ∧ ChartExtension e s g χ ∧
      let c := (N.a : ℂ) * (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^
        Module.finrank F (Space G)
      c ≠ 0 ∧
      (∀ i (t : torus G (x i)) (p : rationalPoints G), φ.val (p⁻¹ * t.val * p) ≠ 0 →
        ∃ z ∈ U i, z.val ∈ e.source ∧ e z.val = t.val) ∧
      (∀ (A : Subgroup (rationalPoints G)) (hA : ∀ a : A, ∀ X : Space G, a.val • X = X)
        (ν : Measure (LeftQuotient A)) (r : LeftQuotient A → rationalPoints G),
        (∀ q, Quotient.mk _ (r q) = q) →
        ∀ {L : Type w} [AddCommGroup L] (B : L → Set (LeftQuotient A)),
          let H := fun T => ∫ q in B T, groupKernel P φ χ (r q) ∂ν
          let K := fun T => truncatedKernel P A hA ν (B T) f g
          (∀ T, H T = c * K T) ∧
          ∀ d p, HasRayExpansion H d p → HasRayExpansion K d (fun ξ T => c⁻¹ * p ξ T)) ∧
      ∀ S : I → Subgroup (rationalPoints G), (∀ i, S i ≤ torus G (x i)) →
      ∀ (ν : ∀ i, Measure (LeftQuotient (S i)))
        (W : ∀ i, LeftQuotient (S i) × LeftQuotient (S i) → ℂ) (a : I → ℂ),
        let J := fun i => fixedCartanPair (x i) (S i) (ν i) (W i) f.val g.val
        let H := fun i => fixedTorusPair (x i) (S i) (ν i) (W i)
          (fun t => (LocalField.residueNormalizedAbsoluteValue F (groupDiscriminant G t) : ℂ)) φ χ
        (∀ i, Integrable (J i) (P.dZ (x i)) → Integrable (H i) (P.measures (x i) (hx i)).dh) ∧
        (∑ i, a i * ∫ t, H i t ∂(P.measures (x i) (hx i)).dh) =
          c * ∑ i, a i * ((N.b (x i) : ℂ) / N.a) * ∫ z, J i z ∂P.dZ (x i)

end Langlands.Endoscopy.LieTrace
