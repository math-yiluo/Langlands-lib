import Langlands.Stabilization.Local.WeightedCharacters.GlobalCharacter
import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter
import Langlands.Stabilization.Descent.ArchimedeanDescent

/-! # Stable global weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory GlobalWeights Classical Finset
open scoped TensorProduct

universe u v w e x t r k b i a

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type x} {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ}

/-- Stable elementary weights with the inverse kernel index of X.4.1.
A block can group several pairs with the same kernel. -/
structure StableWeights (C : GlobalParameter.{w,e,x,t,r}) (S : UnramifiedSystem T E Λ)
    (I : Type k) where
  V : Type b
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  axis : E →ₗ[ℝ] V
  n : I → ∀ l, (T ⧸ S.A l) → ℕ
  block : ∀ i l z, Fin (n i l z) → WeightBlock C.N axis (S.a l)
  fromC : ∀ i l z j, C.Adjoint (block i l z j)
  kernel : ∀ i l z, Fin (n i l z) → Subgroup T
  contains : ∀ i l z j, (S.D l z).subgroupOf T ≤ kernel i l z j
  finite : ∀ i l z j, ((S.D l z).subgroupOf T).relIndex (kernel i l z j) ≠ 0

attribute [instance] StableWeights.norm StableWeights.space

namespace StableWeights

variable {I : Type k} (B : StableWeights.{w,e,x,t,r,k,b} C S I)

def leaf (u : E) (i : I) : S.StableValues := fun l z =>
  ∑ j, (((S.D l z).subgroupOf T).relIndex (B.kernel i l z j) : ℂ)⁻¹ *
    (B.block i l z j).value (B.axis u)

def weight (d : WeightTree I) (l : Λ) (z : ↥(S.support l)) (u : Relative S l) :=
  S.stable (B.leaf u.val) d l z.val

end StableWeights

/-- One summand of the stable semi-global splitting on a stable orbital quotient.
The stable constant term takes values in the tensor product of local stable classes. -/
structure StableIntegral (A : Tests.{u,v}) where
  ι : Type t
  [places : Fintype ι]
  V : ι → Type w
  [groups : ∀ v, Group (V v)]
  [spaces : ∀ v, TopologicalSpace (V v)]
  Ω : ι → Type i
  [ord : ∀ v, PartialOrder (Ω v)]
  [finite : ∀ v, Fintype (Ω v)]
  R : ∀ v, Spectrum.{u,v,w,r,i} (V v) (Ω v)
  top : ∀ v, Ω v
  H : Type a
  [meas : MeasurableSpace H]
  ν : Measure H
  J : H → ∀ v g, ((R v).B g).Test →ₗ[ℂ] ℂ
  restrict : A.Q →ₗ[ℂ] ⨂[ℂ] v, ((R v).SB (top v)).Q
  splitting : Descent.StableSplitting
  coefficient : ℂ

attribute [instance] StableIntegral.places StableIntegral.groups StableIntegral.spaces
  StableIntegral.ord StableIntegral.finite StableIntegral.meas

variable {A : Tests.{u,v}}

def StableIntegral.row (D : StableIntegral.{u,v,w,t,r,i,a} A) (h : D.H) : A.Q →ₗ[ℂ] ℂ :=
  (SemiGlobal.evaluate (fun v => (D.R v).ordinary.stable
    ((D.R v).maps.invariant (D.J h v)) (D.top v))).comp D.restrict

/-- Stable character of the induced representation at height zero, expanded
as in X.4.7 (1). Coefficients may include a finite linear combination of tensors. -/
structure StableInduction (A : Tests.{u,v}) where
  N : ℕ
  term : Fin N → StableIntegral.{u,v,w,t,r,i,a} A

namespace StableInduction

variable (D : StableInduction.{u,v,w,t,r,i,a} A)

def eval (f : A.Q) := ∑ j, (D.term j).coefficient * (D.term j).splitting.factor *
  ∫ h, (D.term j).row h f ∂(D.term j).ν

def Converges : Prop := ∀ j f, Integrable (fun h => (D.term j).row h f) (D.term j).ν

end StableInduction

/-- The intermediate Levi data inside one ambient endoscopic group. -/
structure StableLevis (S : UnramifiedSystem T E Λ) (A : Tests.{u,v}) where
  lifts : ∀ l, Finset ↥(S.support l)
  row : ∀ l, ↥(S.support l) → Relative S l → StableInduction.{u,v,w,t,r,i,a} A

namespace StableLevis

variable {I : Type k} (P : StableLevis.{u,v,w,e,x,t,r,i,a} S A)
    (B : StableWeights.{w,e,x,t,r,k,b} C S I) (d : WeightTree I)
    [MeasurableSpace E] (μ : ∀ l, Measure (Relative S l))

def term (l : Λ) (z : ↥(S.support l)) (f : A.Q) (u : Relative S l) :=
  B.weight d l z u * (P.row l z u).eval f

def Converges : Prop := ∀ l, ∀ z ∈ P.lifts l,
  (∀ᵐ u ∂μ l, (P.row l z u).Converges) ∧ ∀ f, Integrable (P.term B d l z f) (μ l)

def stable [Fintype Λ] (f : A.Q) :=
  ∑ l, ∑ z ∈ P.lifts l, ∫ u, P.term B d l z f u ∂μ l

end StableLevis

/-- The stable formula of X.4.9 (2) on the quotient by stable orbital integrals. -/
def GlobalStableStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Λ : Type x} [Fintype Λ]
    {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ} {I : Type k}
    {A : Tests.{u,v}} (P : StableLevis.{u,v,w,e,x,t,r,i,a} S A)
    (B : StableWeights.{w,e,x,t,r,k,b} C S I) (d : WeightTree I)
    (μ : ∀ l, Measure (Relative S l)), P.Converges B d μ →
    IsLinearMap ℂ (P.stable B d μ) ∧
    ∀ f g : A.Test, (∀ j, A.orbital j f = A.orbital j g) →
      P.stable B d μ (A.classOf f) = P.stable B d μ (A.classOf g)

end Langlands.Stabilization.Local.WeightedCharacters
