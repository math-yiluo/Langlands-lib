import Langlands.Stabilization.Descent.NonstandardWeightedLocal
import Langlands.Stabilization.Descent.NonstandardLevi
import Langlands.Stabilization.Descent.NonstandardProducts

/-! # Globalization of the local nonstandard comparison -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Filter Endoscopy.SimultaneousTransfer Endoscopy.Nonstandard Endoscopy.Weighted
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.Unramified Endoscopy.Weighted.LogGerm
open CharZeroLocalField
open scoped TensorProduct

universe u v w t r a x y b z h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7

variable {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- One place of one Levi tuple in the splitting formula. The simple
coroot orbits outside the Levi are identified with the ones entering
the local factor of the square of dual centres. -/
structure LocalTerm (D : DualCenterData Γ I Ω)
    (j : V →ₗ[ℂ] V') (s : V →ₗ[ℂ] ℂ) (s' : V' →ₗ[ℂ] ℂ) where
  G : BasedDatum.{a,x,y}
  G' : BasedDatum.{b,z,h}
  ψ : Isogeny G G'
  ρ : CommonAction ψ Γ
  M : LeviPair ρ
  q : SimpleCorootMatching M Ω
  orbits : ↥(D.leviᶜ) ≃ ↥((matchedCenter q).leviᶜ)
  scales : ∀ i : ↥(D.leviᶜ), D.b i = (matchedCenter q).b (orbits i)
  F : Type t
  [field : Field F]
  [val : ValuativeRel F]
  [top : TopologicalSpace F]
  [loc : IsNonarchimedeanLocalField F]
  [char : CharZero F]
  prime : 5 < residueChar F
  π : UnramifiedQuotient F Γ
  Y : PairedLieEvaluation.{t,0,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,a,x,y,b,z,h} M π
  R : Type
  [finite : Fintype R]
  S : Finset (R → ℤ)
  small : SmallRootCoordinates S
  A : Tests.{u,v}
  A' : Tests.{u,v}
  B : Tests.{u,v}
  B' : Tests.{u,v}
  [index : TopologicalSpace A.Index]
  E : Tower.{u,v,w} A
  E' : Tower.{u,v,w} A'
  H : Tower.{u,v,w} B
  H' : Tower.{u,v,w} B'
  n : E.Node
  l : E'.Node
  m : Matching A' A
  J : A'.Q →ₗ[ℂ] A.Q
  transfer : m.IsTransfer J
  dense : Dense m.regular
  continuous : ∀ f : A.Q, Continuous fun i => A.eval i f
  C : Type r
  [topC : TopologicalSpace C]
  p : A.Index → C
  Z : Set C
  origin : Z
  U : Set A.Index
  X : Shifts F S A
  X' : Shifts F S A'
  moves : Neighborhood X E E' m p Z U
  deforms : Deformation X X' E E' m J p Z
  exp : ExponentialRows Y m U (E.s n) (E'.s l)
  L' : Filter A'.Index
  K : Filter B.Index
  K' : Filter B'.Index
  P : LeviCover E H (classFilter p origin.val) K
  Q : LeviCover E' H' L' K'
  T : B'.Q →ₗ[ℂ] B.Q
  square : P.Square Q J T
  fst : V →ₗ[ℂ] Dist B
  snd : V' →ₗ[ℂ] Dist B'
  unip : ∀ δ, fst δ ∈ geometricAt B K
  represents : ∀ δ, T.dualMap (fst δ) = snd (j δ)
  first : ∀ δ, s δ = H.s (P.node n) (fst δ)
  second : ∀ δ, s' δ = H'.s (Q.node l) (snd δ)

attribute [instance] LocalTerm.field LocalTerm.val LocalTerm.top LocalTerm.loc LocalTerm.char
  LocalTerm.finite LocalTerm.index LocalTerm.topC

/-- The paired regular Lie identity at every local factor implies both
the local comparisons and the global comparison on the whole tensor. -/
def NonstandardGlobalizationStatement : Prop :=
  ∀ {Γ I Ω : Type} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    {D : DualCenterData Γ I Ω} (N : D.Clearing) {U : Type} [Fintype U]
    {V V' : U → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)]
    {R R' : Type} [Fintype R] [Fintype R'] (e : R ≃ R') (S : R → Square N U)
    (j : ∀ i, V i →ₗ[ℂ] V' i) (s : R → ∀ i, V i →ₗ[ℂ] ℂ) (s' : R' → ∀ i, V' i →ₗ[ℂ] ℂ)
    (f : (⨂[ℂ] i, V i) →ₗ[ℂ] ℂ) (f' : (⨂[ℂ] i, V' i) →ₗ[ℂ] ℂ),
    Splits f (fun k => (S k).first) s → Splits f' (fun k => (S (e.symm k)).second) s' →
    ∀ W : ∀ k i, LocalTerm.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7}
      ((S k).L i) (j i) (s k i) (s' (e k) i),
    (∀ k i, PairedRegularIdentity (W k i).M (W k i).π
      (W k i).Y.j (W k i).Y.S (W k i).Y.T) →
    (∀ k i δ, s k i δ = (((S k).P i).coefficient : ℂ) * s' (e k) i (j i δ)) ∧
    ∀ δ, f δ = (N.coefficient : ℂ) * f' (PiTensorProduct.map j δ)

end Langlands.Stabilization.Descent.Nonstandard.Weighted
