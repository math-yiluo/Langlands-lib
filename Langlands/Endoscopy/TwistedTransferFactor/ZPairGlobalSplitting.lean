import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Endoscopy.TwistedTransferFactor.ZParameter

/-! # The pinning subgroup and a finite splitting quotient for ordinary global endoscopy -/

noncomputable section
open Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Global Generic Parameter CentreLattice ZPair

set_option autoImplicit false
attribute [local instance] pointsTopology

/-- Simultaneous geometric inputs to the matrix z-pair lemma. The action on the
new centre is algebraic and the finite quotient comes from the Galois group. -/
structure ZPair.GlobalSplitting {F : Type} [Field F] [NumberField F] {S : Setting F}
    {D : S.Datum} {R : Realization D} {z : ZExtension R.group.G}
    {J : MatrixLGroup S.W} (d : DualRealization D.datum (AlgebraicClosure F) z J) where
  P : Subgroup D.datum.group
  quotient : IsQuotientMap (fun x : P => source D.datum x)
  pinning : PreservesPinning d P
  Γ : Type
  [group : Group Γ]
  [topology : TopologicalSpace Γ]
  [discrete : DiscreteTopology Γ]
  [finite : Finite Γ]
  σ : S.W →* Γ
  continuous : Continuous σ
  surjective : Function.Surjective σ
  factor : ∃ π : Field.absoluteGaloisGroup F →ₜ* Γ, σ = π.toMonoidHom.comp S.projection.toMonoidHom
  [action : MulDistribMulAction Γ (Points (New (AlgebraicClosure F) z))]
  [continuousAction : ContinuousSMul Γ (Points (New (AlgebraicClosure F) z))]
  equivariant : ∀ w x, d.s w * d.new x = d.new (σ w • x) * d.s w
  algebraic : ∀ γ : Γ, ∃ e : New (AlgebraicClosure F) z ≃+ New (AlgebraicClosure F) z,
    ∀ x : Points (New (AlgebraicClosure F) z), γ • x = x.comp e.toAddMonoidHom.toMultiplicative
  N : Type
  [add : AddCommGroup N]
  [free : Module.Free ℤ N]
  [fg : Module.Finite ℤ N]
  torus : SplittingTorus d P σ N

/-- Geometric splitting in the ordinary case of the argument of
Kottwitz and Shelstad, §2.2, Lemma 2.2.A. -/
def ZPairGlobalSplittingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
    (R : Realization D) (z : ZExtension R.group.G), IsQuasiSplit z.H →
    ∀ {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F z.H L)
      (s : Field.absoluteGaloisGroup F →* ComplexGL L.n), IsSplittingSection M s →
    ∀ d : DualRealization D.datum (AlgebraicClosure F) z (L.weilPullback S.projection.toMonoidHom),
    (∀ w, (d.s w).val = (s (S.projection w), w)) →
    RespectsGalois d S.projection.toMonoidHom →
    (∀ w, ∃ x : D.datum.group, source D.datum x = w ∧
      ∀ h k : (source D.datum).ker, x * h.val = k.val * x → d.s w * d.i h = d.i k * d.s w) →
    (let b₀ := chosenChoice F R.group.G z.isZExtension.target_reductive
     ∀ χ, matrix D.datum (d.old χ).val = R.dualModel.embed b₀
       (χ.comp (b₀.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative)) →
    Nonempty (GlobalSplitting (S := S) (D := D) (R := R) d)

end Langlands.Endoscopy.TwistedTransferFactor
