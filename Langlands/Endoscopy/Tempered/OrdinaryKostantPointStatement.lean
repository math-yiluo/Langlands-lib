import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.Tempered.KostantOrbitSelectionStatement

/-! # The Kostant point in an ordinary transfer row -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted StableOrbit
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u v w

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 1200000 in
/-- In a quasi-split ordinary row, unique incidence at the pinned lowering vector
selects a representative rationally conjugate to the Kostant value. -/
def OrdinaryKostantPointStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [Field K] [Algebra F K] [IsAlgClosure F K]
    {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K M M H) [IsAffineHom C.pinS.torus.toGrp.X.hom]
    {D : OrdinaryData M H} (r : OrdinaryRow K D),
    let p := C.pinS.toSplitPinning
    let e := Lie.kernelBaseChangeLinearEquiv F K M K
    let B := GeometricLie.Points K M
    let J := GeometricLie.extend K M
    ∀ (z : RegularCartan p),
      (∀ y, D.image r.y y ↔ ∃ g : B, g • (J y).val = e z.vector) →
    ∀ {G : Type v} [Group G] {V : Type w} [AddCommGroup V] [Module F V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V] [MulAction G V]
      (φ : G ≃* rationalPoints M) (A : V ≃ₗ[F] RationalLie.Space M),
      (∀ g y, A (g • y) = φ g • A y) →
    ∀ (x : V) (s : Fˣ) (i₀ : Fin r.X.n),
      e.symm (J (A x)).val = principalMinus p →
      Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) →
      (∀ i, x ∈ closure (Set.range (fun q : ℕ × G =>
        (s ^ 2) ^ q.1 • (q.2⁻¹ • A.symm (r.X.point i)))) ↔ i = i₀) →
      ∃ (W : KostantChart (K ≃ₐ[F] K) B (Additive (lieKernel M K)) z)
        (y : RationalLie.Space M) (b : Fin r.X.n → Transporter B (J y)),
        W.group = (Lie.affineBaseChangeEquiv F K M K).symm ∧ W.lie = e.symm.toEquiv ∧
        D.image r.y y ∧ IsKostantValue p z.vector (W.lie (J y).val) ∧
        (∀ i, (b i).val • (J y).val = (J (r.X.point i)).val) ∧
        (∀ σ : K ≃ₐ[F] K, σ • (b i₀).val = (b i₀).val) ∧
        ∀ i, (∃ g : rationalPoints M, g • r.X.point i = y) ↔ i = i₀

end Langlands.Endoscopy.Tempered
