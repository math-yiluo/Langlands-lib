import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.KostantNormalization

/-! # The rational class selected by incidence at the lowering vector -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted StableOrbit
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u v w i

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 2400000 in
/-- Compare a row of orbits in a linear model with the rational pinned slice.
The orbit selected by contraction is exactly the class of the slice point. -/
def KostantOrbitSelectionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [Field K] [Algebra F K] [IsGalois F K] [IsSepClosed K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom],
    (∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) → GoodCharacteristic K P.base →
    let p := P.toSplitPinning
    let e := Lie.kernelBaseChangeLinearEquiv F K M K
    let B := GeometricLie.Points K M
    ∀ {G : Type v} [Group G] {V : Type w} [AddCommGroup V] [Module F V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V] [MulAction G V]
      (φ : G ≃* rationalPoints M) (A : V ≃ₗ[F] RationalLie.Space M),
      (∀ g y, A (g • y) = φ g • A y) →
      let J := fun y : V => GeometricLie.extend K M (A y)
      let ρ := (GaloisPoint.extend F K M).comp
        ((AffineWeil.sectionsCoeffEquiv F M).toMonoidHom.comp φ.toMonoidHom)
      (∀ g (σ : K ≃ₐ[F] K), σ • ρ g = ρ g) ∧
      (∀ g y, (J (g • y)).val = ρ g • (J y).val) ∧
      ∀ (z : RegularCartan p) (x : V) (s : Fˣ) {I : Type i} (X : I → V) (i₀ : I),
        e.symm (J x).val = principalMinus p →
        Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) →
        (∀ i, ∃ g : B, g • (J (X i)).val = e z.vector) →
        (∀ y, (∃ g : B, g • (J y).val = e z.vector) → ∃ i, ∃ g : G, g⁻¹ • X i = y) →
        (∀ i, x ∈ closure (Set.range (fun q : ℕ × G => (s ^ 2) ^ q.1 • (q.2⁻¹ • X i))) ↔ i = i₀) →
        ∃ C : KostantChart (K ≃ₐ[F] K) B (Additive (lieKernel M K)) z,
          C.group = (Lie.affineBaseChangeEquiv F K M K).symm ∧ C.lie = e.symm.toEquiv ∧
          ∃ y : V, IsKostantValue p z.vector (C.lie (J y).val) ∧
            (∃ g : B, g • (J y).val = e z.vector) ∧
            (∃ b : I → Transporter B (J y), ∀ i, (b i).val • (J y).val = (J (X i)).val) ∧
            ∀ i, (∃ g : G, g • X i = y) ↔ i = i₀

end Langlands.Endoscopy.Tempered
