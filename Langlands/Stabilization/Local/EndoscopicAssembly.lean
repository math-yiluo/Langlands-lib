import Langlands.Stabilization.Local.CompactThetaExtension
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Simultaneous transfer on almost compact classes, MW VIII.3.4–5 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w t r s k z

/-- Compact transfer in orbital coordinates for a Levi, with the uniform
level bound for inverse transfer. All heights use one ambient affine chart. -/
structure TransferChart (M : LeviChart.{u,v,w}) (D : Diagram.{u,w,t}) where
  coord : M.orb.compact.Q ≃ₗ[ℂ] D.source.Q
  T : D.source.Q →ₗ[ℂ] D.Elliptic
  image : D.Image T
  rows : ∀ e, Matching M.orb.compact (D.stable (D.top e))
  determines : ∀ e, (rows e).Determines
  matched : ∀ e, (rows e).IsTransfer ((LinearMap.proj e).comp (T.comp coord.toLinearMap))
  ht : ∀ e, (D.stable (D.top e)).Index → M.A
  height : ∀ e (j : (rows e).regular) i, i ∈ ((rows e).coeff j).support → M.orb.ht i = ht e j.val
  Level : D.E → Type r
  atLevel : ∀ e, Level e → Submodule ℂ (D.stable (D.top e)).Q
  bound : ∀ L : ∀ e, Level e, ∃ K : CompactOpenSubgroup M.G, ∀ x : M.orb.compact.Q,
    (∀ e, T (coord x) e ∈ atLevel e (L e)) →
    ∃ f : SchwartzBruhat M.G, IsBiInvariant K.toSubgroup f ∧ M.orb.compact.classOf f = x

namespace TransferChart
variable {M : LeviChart.{u,v,w}} {D : Diagram.{u,w,t}} (P : TransferChart.{u,v,w,t,r} M D)
    {X : Type s} [AddCommGroup X] [Module ℂ X]

/-- The simultaneous transfer in height components. -/
def transfer : M.orb.almost.Q →ₗ[ℂ] (M.A → D.Elliptic) :=
  LinearMap.pi fun y => P.T.comp (P.coord.toLinearMap.comp (M.orb.component y))

/-- The first maps at the elliptic data, including the extended pairs for
relevant constant terms, given in height components. -/
def Admissible (Φ : X →ₗ[ℂ] (M.A → D.Extended)) : Prop :=
  ∀ x, (∀ y, Φ x y ∈ D.simultaneous) ∧
    (∀ y e (j : (P.rows e).regular), P.ht e j.val ≠ y →
      (D.stable (D.top e)).eval j.val (Φ x y (D.top e)) = 0) ∧
    ∀ e, ∃ L : P.Level e, ∀ y, Φ x y (D.top e) ∈ P.atLevel e L

/-- Defining transfer equation of VIII.3.4. -/
def Realizes (Φ : X →ₗ[ℂ] (M.A → D.Extended)) (θ : X →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  ∀ x y e, P.transfer (θ x) y e = Φ x y (D.top e)

/-- Existence and uniqueness including uniform level across the height pieces. -/
def AssemblyStatement : Prop :=
  ∀ {M : LeviChart.{u,v,w}} {D : Diagram.{u,w,t}} (P : TransferChart.{u,v,w,t,r} M D),
    Function.Injective P.transfer ∧
    ∀ {X : Type s} [AddCommGroup X] [Module ℂ X] (Φ : X →ₗ[ℂ] (M.A → D.Extended)),
    P.Admissible Φ → ∃! θ, P.Realizes Φ θ

/-- Passage of descent to the assembled map. Each elliptic datum downstairs
has a relevant occurrence upstairs with compatible constant term. -/
def InductionStatement : Prop :=
  ∀ {M R : LeviChart.{u,v,w}} {D N : Diagram.{u,w,t}} (P : TransferChart.{u,v,w,t,r} M D)
    (Q : TransferChart.{u,v,w,t,r} R N) {X : Type s} [AddCommGroup X] [Module ℂ X]
    {J : Type k} [Fintype J] {Y : J → Tests.{u,w}}
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (aG aR aM : Submodule ℝ E) (aL : J → Submodule ℝ E)
    (Φ : X →ₗ[ℂ] (M.A → D.Extended)) (θ : X →ₗ[ℂ] M.orb.almost.Q)
    (Ψ : ∀ L, (Y L).Q →ₗ[ℂ] (R.A → N.Extended)) (η : ∀ L, (Y L).Q →ₗ[ℂ] R.orb.almost.Q)
    (p : M.orb.almost.Q →ₗ[ℂ] R.orb.almost.Q) (c : ∀ L, X →ₗ[ℂ] (Y L).Q),
    P.Realizes Φ θ → (∀ L, Q.Realizes (Ψ L) (η L)) →
    (∀ e : N.E, ∃ (b : D.E) (q : (M.A → (D.stable (D.top b)).Q) →ₗ[ℂ]
        (R.A → (N.stable (N.top e)).Q)),
      (∀ x y, Q.transfer (p x) y e = q (fun z => P.transfer x z b) y) ∧
      ∀ x y, q (fun z => Φ x z (D.top b)) y = ∑ L,
        (Weighted.descentD aG aR aM (aL L) : ℂ) • Ψ L (c L x) y (N.top e)) →
    ∀ x, p (θ x) = ∑ L, (Weighted.descentD aG aR aM (aL L) : ℂ) • η L (c L x)

def EndoscopicAssemblyStatement : Prop :=
  AssemblyStatement.{u,v,w,t,r,s} ∧ InductionStatement.{u,v,w,t,r,s,k,z}

end TransferChart
end Langlands.Stabilization.Local
