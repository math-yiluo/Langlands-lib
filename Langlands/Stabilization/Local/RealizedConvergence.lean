import Langlands.Stabilization.Local.MixedSpectrum
import Langlands.Stabilization.Local.CutExpansion
import Langlands.Stabilization.Local.UncutLimit
import Langlands.Stabilization.Local.TypeImage
import Langlands.Stabilization.Local.TensorInsertion

/-! # Absolute convergence for a realized discrete spectrum with local tensor actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace FourierTransform SchwartzMap ContDiff
open scoped TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.RealizedConvergence

open AdelicInduction Weighted PadicTraceBound FiniteEpsilon FiniteTraceBound MixedTrace LeviPeak
open Langlands.Stabilization.Local.Spectral CutExpansion
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe u v

/-- The compact cuts land in an embedded tensor product. On pure tensors
the uncut weak coefficients come from a sum of one-place insertions. -/
def TensorAction {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {H : AdelicTwist F M} {L : AdelicDiscreteModel H} (h : Cut L)
    (σ : AdelicOmegaRep.{0,v} H) {I J : Type} [Fintype I] [Fintype J]
    (z : ℂ) (a b : I ⊕ J → L.A → ℂ) : Prop :=
  ∃ (E : I ⊕ J → Type u) (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module ℂ (E i))
    (e : (⨂[ℂ] i, E i) →ₗ[ℂ] σ.core), Function.Injective e ∧
    (∀ X p : L.A, ∀ f : H.Test,
      (∀ y, f.val y = (𝐞 (-⟪L.B.height y, p⟫) : ℂ) * (h.test X).val y) →
      (σ.twistedOperator f).val.range ≤ e.range) ∧
    ∀ p : L.A, ∃ A B : ∀ i, finiteRankEnd (E i),
      (∀ i, FiniteRankEnd.trace (A i) = a i p) ∧ (∀ i, FiniteRankEnd.trace (B i) = b i p) ∧
      ∀ (x : ∀ i, E i) (ℓ : σ.V →L[ℂ] ℂ),
        (∫ y, (𝐞 (-⟪L.B.height y, p⟫) : ℂ) *
          (h.h y * ℓ (σ.rho y (σ.twist (e (PiTensorProduct.tprod ℂ x)).val))) ∂Measure.haar) =
          ℓ (z • (e (TensorInsertion.insert A B x)).val)

/-- For a realized semi-finite spectrum, compute the selected traces and
their sums from the mixed local action, counting and decay estimates. -/
def Statement : Prop :=
  TypeImage.Statement.{v} → UncutLimit.Statement.{v} → TensorInsertion.Statement.{u,v} →
  HeightModulation.Statement.{v,0} → CutOperator.Statement.{v} → CutExpansion.Statement.{v,0} →
  PadicTraceBound.Statement.{u} → EpsilonBound.Statement.{u} → FiniteTraceBound.Statement.{u} →
  MixedTrace.Statement.{u} → MixedInversion.Statement.{u} → CutSpectrum.Statement →
  MixedSpectrum.Statement.{u,v} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    {K : AdelicLevels F M} {ram V : Finset (FinitePlace F)} {I : Type}
    (P : AdelicSpectrum.{v,0} H K ram I) (d : I → ℂ) (N : AdelicSpectralNorms H)
    (L : AdelicDiscreteModel H), L.Realizes K P N d → ram ⊆ V →
    ∀ (h : Cut L) (T : TestTypes (K.full H)),
      (∀ X, ContDiff ℝ ∞ (h.b X)) → (∀ X, T.Contains (K.full H).subtype (h.test X).val) →
      (∀ i : Rows P d V T, FiniteDimensional ℂ (TypeImage.copies (P.rep i.val) (K.full H).subtype T.left)) →
      (∀ (i : Rows P d V T) (x : (P.rep i.val).core) (ℓ : (P.rep i.val).V →L[ℂ] ℂ),
        Integrable (fun y => h.h y * ℓ ((P.rep i.val).rho y ((P.rep i.val).twist x.val))) Measure.haar) →
    ∀ (S : Family R V) (f : S.Test) (Ω : ∀ v, Set (Unitary.{u} (S.A v).levi.X)),
      Conditions f Ω →
    ∀ (π : Rows P d V T → Reps.{u} S), (∀ i v, π i v ∈ Ω v) →
    ∀ s : L.A → Parameters S, (∀ v x, ∃ y : L.A, ∀ p, phase x (s p v) = (𝐞 ⟪p, y⟫ : ℂ)) →
    ∀ (m : NumberField.InfinitePlace F → Rows P d V T → ℝ)
      (a b : NumberField.InfinitePlace F → Rows P d V T → 𝓢(L.A, ℂ)),
      (∀ v, Rapid (m v) (fun i => a v i)) → (∀ v, Rapid (m v) (fun i => b v i)) →
    ∀ z : Rows P d V T → ℂ,
      (∀ i : Rows P d V T, TensorAction.{u,v} (I := ↥V) (J := NumberField.InfinitePlace F)
        h (P.rep i.val) (z i)
        (Sum.elim (fun k p => (π i k).almost (S.compact k (f k)) (s p k)) (fun v p => a v i p))
        (Sum.elim (fun k p => (π i k).almost (Twisted.epsilon (S.C k) (S.B k) (f k)) (s p k))
          (fun v p => b v i p))) →
      let w := fun i : Rows P d V T => d i.val * z i
      let g := fun i p => w i * row f π s (fun v i => a v i) (fun v i => b v i) i p
      MixedSpectrum.Counted w (fun i => ∑ v, |m v i|) →
      ∃ l : Rows P d V T → Labels H K V,
        (∀ i, (l i).1 = P.infinitesimal i.val ∧
          (P.rep i.val).HasSphericalLabel K V (l i).2) ∧
        (∀ i, ∃ A, CutOperator.Uncut h (P.rep i.val) A ∧
          ∀ p, d i.val * FiniteRankEnd.trace (A p) = g i p) ∧
        (∀ i, Integrable (g i) ∧ Integrable (𝓕⁻ (g i))) ∧
        (∀ n : ℕ, Summable (fun i => ∫ p, (1 + ‖p‖)^n * ‖g i p‖)) ∧
        (∀ j : Labels H K V, Finite {i // l i = j} ∧ Integrable (height h j) ∧
          frequency h j = CutSpectrum.selected l g j) ∧
        Absolute h K V ∧
        (∀ X, HasSum (fun j : Labels H K V => height h j X) (∑' i, 𝓕⁻ (g i) X)) ∧
        (∀ p, HasSum (fun j : Labels H K V => frequency h j p) (∑' i, g i p)) ∧
        HasSum (fun j : Labels H K V => ∫ p, frequency h j p) (∑' i, ∫ p, g i p)

#check TensorAction
#check Statement

end Langlands.Stabilization.Local.RealizedConvergence
