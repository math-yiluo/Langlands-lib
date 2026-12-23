import Langlands.Stabilization.Local.WeightedCharacters.ArthurTrick
import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter

/-! # Transfer of semi-global weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset SemiGlobal
open scoped _root_.Topology

universe u v w k r i a b c d e y n p q t x

/-- Local data for Arthur's argument with the inducing representation and
its decomposition fixed as the test and height vary. The parameter has
already been restricted from the global spectral space. -/
structure LocalTransferFamily {σ : Type p} {W : Type w} [Group W] [TopologicalSpace W]
    {Y : Type b} (regular : Set (σ → ℂ))
    (B : LocalCharacter.{u,v,w,r,i,max p b} W ((σ → ℂ) × Y))
    (I : (σ → ℂ) → Y → B.A.Q →ₗ[ℂ] ℂ) where
  Z : Type
  [group : CommGroup Z]
  χ : Z →* ℂˣ
  R : Type q
  [add : AddCommGroup R]
  [module : Module ℂ R]
  π : R
  generators : Set R
  decompose : (∀ t, ‖(χ t : ℂ)‖ = 1) → π ∈ Submodule.span ℂ generators
  domain : R → Set (σ → ℂ)
  near : ∀ g ∈ generators, domain g ∈ 𝓝 0
  orig : (σ → ℂ) → Y → B.A.Q → R →ₗ[ℂ] ℂ
  trans : (σ → ℂ) → Y → B.A.Q → R →ₗ[ℂ] ℂ
  ordinary : ∀ z ∈ regular, ∀ h f, orig z h f π = I z h f
  endoscopic : ∀ z ∈ regular, ∀ h f, trans z h f π = B.endoscopic f (z, h)
  term : ∀ g ∈ generators, ∀ z ∈ domain g ∩ regular, Y → B.A.Q →
    ArthurTerm.{u,v,x,w,r,i,a,b,c,d,e,y,n} W
  onOrig : ∀ g hg z hz h f, orig z h f g = (term g hg z hz h f).ordinary
  onTrans : ∀ g hg z hz h f, trans z h f g = (term g hg z hz h f).endoscopic

attribute [instance] LocalTransferFamily.group LocalTransferFamily.add LocalTransferFamily.module

/-- One tensor constituent in X.4.8. The two global orbital spaces use
coordinates on the same test quotient. The local systems are shared. -/
structure PlaceComparison {σ : Type p} (A : Tests.{u,v}) (regular : Set (σ → ℂ)) where
  W : Type k
  [grp : Group W]
  [top : TopologicalSpace W]
  ι : Type t
  [finite : Fintype ι]
  V : ι → Type w
  [groups : ∀ v, Group (V v)]
  [spaces : ∀ v, TopologicalSpace (V v)]
  Y : ι → Type b
  H : Type y
  [meas : MeasurableSpace H]
  μ : Measure H
  height : H → ∀ v, Y v
  Γ : Type x
  [order : PartialOrder Γ]
  [levis : Fintype Γ]
  g : Γ
  Λ : ι → Type x
  [orders : ∀ v, PartialOrder (Λ v)]
  [locLevis : ∀ v, Fintype (Λ v)]
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  P : PlaceSpaces Γ (∀ v, Λ v) E
  D : PlaceCharacter.{u,v,w,k,r,i,max p b,t,x} W V (fun v => (σ → ℂ) × Y v) (P.d g)
  B : Γ → Tests.{u,v}
  src : A.Q ≃ₗ[ℂ] (B g).Q
  tgt : A.Q ≃ₗ[ℂ] D.A.Q
  T : Terms B (fun v l => (D.localAt v l).A)
  C : CompactSystem B
  L : ∀ v, CompactSystem (fun l => (D.localAt v l).A)
  split : Splitting P T C L
  constant : ∀ l f, D.constant l (tgt f) = T.orbital g l.val (src f)
  compatible : ∀ f, D.Compatible (tgt f)
  converges : ∀ z ∈ regular, ∀ f, D.Converges μ (fun h v => (z, height h v)) (tgt f)
  J : (σ → ℂ) → ∀ v, Y v → ∀ l, (D.localAt v l).A.Test →ₗ[ℂ] ℂ
  I : (σ → ℂ) → ∀ v, Y v → CompactSystem.Row (fun l => (D.localAt v l).A) ℂ
  J₀ : (σ → ℂ) → ∀ m, (B m).Test →ₗ[ℂ] ℂ
  I₀ : (σ → ℂ) → CompactSystem.Row B ℂ
  recLocal : ∀ z ∈ regular, ∀ v h, (L v).Recursion (J z v h) (I z v h)
  recGlobal : ∀ z ∈ regular, C.Recursion (J₀ z) (I₀ z)
  integrable : ∀ z ∈ regular, ∀ m l, P.d m l ≠ 0 →
    (∀ f, Integrable (fun h => evaluate (fun v => J z v (height h v) (l v)) (T.test m l f)) μ) ∧
    ∀ f, Integrable (fun h => evaluate (fun v => I z v (height h v) (l v)) (T.orbital m l f)) μ
  formula : ∀ z ∈ regular, ∀ m f, J₀ z m f = ∑ l, (P.d m l : ℂ) * ∫ h,
    evaluate (fun v => J z v (height h v) (l v)) (T.test m l f) ∂μ
  family : ∀ v l, LocalTransferFamily.{u,v,w,r,i,a,b,c,d,e,y,n,p,q,x}
    regular (D.localAt v l) (fun z h => I z v h l)

attribute [instance] PlaceComparison.grp PlaceComparison.top PlaceComparison.finite
  PlaceComparison.groups PlaceComparison.spaces PlaceComparison.meas PlaceComparison.order
  PlaceComparison.levis PlaceComparison.orders PlaceComparison.locLevis PlaceComparison.norm
  PlaceComparison.inner PlaceComparison.fd

namespace PlaceComparison

variable {σ : Type p} {A : Tests.{u,v}} {regular : Set (σ → ℂ)}
    (Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A regular)

def UnitaryCentre : Prop := ∀ v l t, ‖((Q.family v l).χ t : ℂ)‖ = 1

def LocalEquality (z : σ → ℂ) : Prop := ∀ v l h f,
  (Q.D.localAt v l).endoscopic f (z, h) = Q.I z v h l f

def ordinary (z : σ → ℂ) (f : A.Q) := Q.I₀ z Q.g (Q.src f)

def endoscopic (z : σ → ℂ) (f : A.Q) :=
  Q.D.endoscopic Q.μ (fun h v => (z, Q.height h v)) (Q.tgt f)

/-- Weak extension to zero along the common regular locus. -/
def Extends (S : Set (σ → ℂ)) (F : (σ → ℂ) → A.Q → ℂ) (τ : A.Q →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, Tendsto (fun z => F z f) (𝓝[S] 0) (𝓝 (τ f))

end PlaceComparison

open PlaceComparison

/-- MW X.4.8, including the remark on evaluation at zero from either side. -/
def SemiGlobalTransferStatement : Prop :=
  ∀ {σ : Type p} [Fintype σ] {A : Tests.{u,v}} {S : Set (σ → ℂ)},
    (∀ Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A S,
      (∀ z ∈ S, Q.LocalEquality z → Q.endoscopic z = Q.ordinary z) ∧
      (Q.UnitaryCentre → ∀ᶠ z in 𝓝 0, z ∈ S → Q.LocalEquality z)) ∧
    ∀ {κ : Type q} [Fintype κ]
      (Q : κ → PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A S)
      (c : κ → ℂ), (∀ j, (Q j).UnitaryCentre) →
      let E := fun z f => ∑ j, c j * (Q j).endoscopic z f
      let I := fun z f => ∑ j, c j * (Q j).ordinary z f
      (∃ U ∈ 𝓝 (0 : σ → ℂ), IsOpen U ∧ ∀ z ∈ U ∩ S, E z = I z) ∧
      (∀ τ : A.Q →ₗ[ℂ] ℂ, Extends S E τ ↔ Extends S I τ) ∧
      (0 ∈ closure S → ∀ τ ρ : A.Q →ₗ[ℂ] ℂ, Extends S E τ → Extends S I ρ → τ = ρ)

end Langlands.Stabilization.Local.WeightedCharacters
