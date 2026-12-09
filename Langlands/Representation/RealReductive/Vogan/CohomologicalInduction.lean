import Langlands.Representation.Archimedean.RelativeCohomologyRestriction
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant

/-! # The right cohomological parabolic induction functor

The module specifies representatives using the two restriction adjunctions and an
injective resolution. See Vogan, *Representations of Real Reductive Lie Groups*
(1981), Lemmas 6.1.22 and 6.2.10 and Definitions 6.2.11 and 6.3.1.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w u' v' w' u'' v''

/-- A pair map respects restriction of modules if the group map is continuous and sends
tangent curves to tangent curves with the image tangent vector. -/
def RelativePairHom.IsGeometric {K : Type u} [Group K] [TopologicalSpace K]
    {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
    {K' : Type u'} [Group K'] [TopologicalSpace K']
    {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
    (i : P.RelativePairHom Q) : Prop :=
  Continuous i.groupHom ∧
    ∀ γ X, P.IsTangent γ X → Q.IsTangent (fun t => i.groupHom (γ t)) (i.lieHom X)

/-- A carrier and the two compatible actions of a Harish-Chandra pair. -/
structure ModuleRep {K : Type u} [Group K] [TopologicalSpace K]
    {L : Type v} [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L) where
  Space : Type w
  [addCommGroup : AddCommGroup Space]
  [complexModule : Module ℂ Space]
  groupAction : Representation ℂ K Space
  lieAction : L →ₗ⁅ℂ⁆ Module.End ℂ Space
  isGKModule : P.IsGKModule groupAction lieAction

attribute [instance] ModuleRep.addCommGroup ModuleRep.complexModule

namespace ModuleRep

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- A map from `X` to the restriction of `Y` along maps of the two actions. -/
def IntertwinesAlong (X : ModuleRep.{u, v, w} P) (Y : ModuleRep.{u', v', w'} Q)
    (iK : K →* K') (iL : L →ₗ⁅ℂ⁆ L') (f : X.Space →ₗ[ℂ] Y.Space) : Prop :=
  (∀ k x, f (X.groupAction k x) = Y.groupAction (iK k) (f x)) ∧
  ∀ a x, f (X.lieAction a x) = Y.lieAction (iL a) (f x)

/-- A linear map intertwines both actions of the same pair. -/
abbrev Intertwines (X : ModuleRep.{u, v, w} P) (Y : ModuleRep.{u, v, w'} P)
    (f : X.Space →ₗ[ℂ] Y.Space) : Prop :=
  X.IntertwinesAlong Y (MonoidHom.id K) (LieHom.id : L →ₗ⁅ℂ⁆ L) f

/-- Equivalence of the two actions along the indicated identifications of the pairs. -/
def IsEquivalentAlong (X : ModuleRep.{u, v, w} P) (Y : ModuleRep.{u', v', w'} Q)
    (iK : K →* K') (iL : L →ₗ⁅ℂ⁆ L') : Prop :=
  ∃ e : X.Space ≃ₗ[ℂ] Y.Space, X.IntertwinesAlong Y iK iL e.toLinearMap

/-- Isomorphism of Harish-Chandra modules. -/
abbrev IsEquivalent (X : ModuleRep.{u, v, w} P) (Y : ModuleRep.{u, v, w'} P) : Prop :=
  ∃ e : X.Space ≃ₗ[ℂ] Y.Space, X.Intertwines Y e.toLinearMap

/-- The counit representing the right adjoint to restriction along a geometric map `i`.
The arrows `f` and `g` factor a map from a test module of the larger pair to `W`. -/
def IsRightAdjointValue (i : P.RelativePairHom Q) (W : ModuleRep.{u, v, w} P)
    (V : ModuleRep.{u', v', w} Q) (counit : V.Space →ₗ[ℂ] W.Space) : Prop :=
  i.IsGeometric ∧
  (∀ k x, counit (V.groupAction (i.groupHom k) x) = W.groupAction k (counit x)) ∧
  (∀ a x, counit (V.lieAction (i.lieHom a) x) = W.lieAction a (counit x)) ∧
  ∀ (T : ModuleRep.{u', v', w} Q) (f : T.Space →ₗ[ℂ] W.Space),
    (∀ k x, f (T.groupAction (i.groupHom k) x) = W.groupAction k (f x)) →
    (∀ a x, f (T.lieAction (i.lieHom a) x) = W.lieAction a (f x)) →
    ∃! g : T.Space →ₗ[ℂ] V.Space, T.Intertwines V g ∧ counit.comp g = f

/-- Injectivity in the category of modules of the pair, expressed by extension across
injective intertwiners. -/
def IsInjective (I : ModuleRep.{u, v, w} P) : Prop :=
  ∀ (X Y : ModuleRep.{u, v, w} P) (i : X.Space →ₗ[ℂ] Y.Space) (f : X.Space →ₗ[ℂ] I.Space),
    X.Intertwines Y i → Function.Injective i → X.Intertwines I f →
    ∃ g : Y.Space →ₗ[ℂ] I.Space, Y.Intertwines I g ∧ g.comp i = f

end ModuleRep

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- A nonnegative cochain complex of modules of the pair. -/
structure ModuleCochainComplex (P : HarishChandraPair K L) where
  term : ℕ → ModuleRep.{u, v, w} P
  d : (n : ℕ) → (term n).Space →ₗ[ℂ] (term (n + 1)).Space
  d_intertwines : ∀ n, (term n).Intertwines (term (n + 1)) (d n)
  d_comp_d : ∀ n, (d (n + 1)).comp (d n) = 0

namespace ModuleCochainComplex

/-- The image of the termwise right adjoint, with the adjoint maps on differentials. -/
def IsRightAdjointComplex (i : P.RelativePairHom Q) (I : ModuleCochainComplex.{u, v, w} P)
    (J : ModuleCochainComplex.{u', v', w} Q) : Prop :=
  ∃ c : (n : ℕ) → (J.term n).Space →ₗ[ℂ] (I.term n).Space,
    (∀ n, ModuleRep.IsRightAdjointValue i (I.term n) (J.term n) (c n)) ∧
    ∀ n, (c (n + 1)).comp (J.d n) = (I.d n).comp (c n)

/-- Exactness of `0 → V → I⁰ → I¹ → ⋯` with injective terms. -/
def IsInjectiveResolution (I : ModuleCochainComplex.{u, v, w} P)
    (V : ModuleRep.{u, v, w} P) : Prop :=
  (∀ n, (I.term n).IsInjective) ∧
  ∃ f : V.Space →ₗ[ℂ] (I.term 0).Space,
    V.Intertwines (I.term 0) f ∧ Function.Injective f ∧
    LinearMap.range f = LinearMap.ker (I.d 0) ∧
    ∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n + 1))

/-- The boundaries in the underlying space of the indicated term. -/
def boundaries (J : ModuleCochainComplex.{u, v, w} P) :
    (n : ℕ) → Submodule ℂ (J.term n).Space
  | 0 => ⊥
  | n + 1 => LinearMap.range (J.d n)

/-- A representative of the quotient of cycles by boundaries, with both quotient actions. -/
def IsCohomology (J : ModuleCochainComplex.{u, v, w} P) (n : ℕ)
    (H : ModuleRep.{u, v, w'} P) : Prop :=
  ∃ p : LinearMap.ker (J.d n) →ₗ[ℂ] H.Space,
    Function.Surjective p ∧ LinearMap.ker p = (J.boundaries n).comap (LinearMap.ker (J.d n)).subtype ∧
    (∀ k (x : LinearMap.ker (J.d n)), ∃ h : (J.term n).groupAction k x ∈ LinearMap.ker (J.d n),
      p ⟨(J.term n).groupAction k x, h⟩ = H.groupAction k (p x)) ∧
    ∀ a (x : LinearMap.ker (J.d n)), ∃ h : (J.term n).lieAction a x ∈ LinearMap.ker (J.d n),
      p ⟨(J.term n).lieAction a x, h⟩ = H.lieAction a (p x)

end ModuleCochainComplex

/-- The value of the `n`th right-derived functor of the right adjoint to restriction.
For `(𝔤,B) → (𝔤,K)` this is the Zuckerman functor, including when `K` is disconnected. -/
def IsDerivedRightAdjointValue (i : P.RelativePairHom Q) (n : ℕ)
    (V : ModuleRep.{u, v, w} P) (H : ModuleRep.{u', v', w'} Q) : Prop :=
  ∃ (I : ModuleCochainComplex.{u, v, w} P) (J : ModuleCochainComplex.{u', v', w} Q),
    I.IsInjectiveResolution V ∧ I.IsRightAdjointComplex i J ∧ J.IsCohomology n H

section Determinant

variable {𝔩 : Type v''} [LieRing 𝔩] [LieAlgebra ℂ 𝔩] {Pₗ : HarishChandraPair K 𝔩}

/-- The scalar describing the infinitesimal action on the top exterior power of an
invariant subspace under a Lie bracket. -/
def determinantDifferential (U : Submodule ℂ L) [FiniteDimensional ℂ U]
    (X : L) (h : ∀ Y ∈ U, ⁅X, Y⁆ ∈ U) : ℂ :=
  LinearMap.trace ℂ U ((LieAlgebra.ad ℂ L X).restrict h)

/-- Twist the inflation along `π : 𝔮 → 𝔩` by the top exterior power of an ideal `U`.
The determinant and trace describe the action on that line in any linear trivialization. -/
def IsDeterminantTwist (π : L →ₗ⁅ℂ⁆ 𝔩) (U : Submodule ℂ L) [FiniteDimensional ℂ U]
    (hK : ∀ k (X : L), X ∈ U → P.ad k X ∈ U)
    (hL : ∀ X Y : L, Y ∈ U → ⁅X, Y⁆ ∈ U)
    (W : ModuleRep.{u, v'', w'} Pₗ) (V : ModuleRep.{u, v, w} P) : Prop :=
  ∃ e : V.Space ≃ₗ[ℂ] W.Space,
    (∀ k x, e (V.groupAction k x) = (LinearMap.det ((P.ad k).restrict (hK k))) •
      W.groupAction k (e x)) ∧
    ∀ X x, e (V.lieAction X x) =
      W.lieAction (π X) (e x) + determinantDifferential U X (hL X) • e x

end Determinant

variable {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {Q' : HarishChandraPair K'' L''}

/-- The coinduced module followed by the derived Zuckerman functor. The input is the
inflated and determinant-twisted module of the parabolic pair. -/
def IsCohomologicallyInducedFromTwist (i : P.RelativePairHom Q) (j : Q.RelativePairHom Q')
    (n : ℕ) (W : ModuleRep.{u, v, w} P) (X : ModuleRep.{u'', v'', w'} Q') : Prop :=
  ∃ (C : ModuleRep.{u', v', w} Q) (e : C.Space →ₗ[ℂ] W.Space),
    ModuleRep.IsRightAdjointValue i W C e ∧ IsDerivedRightAdjointValue j n C X

end Langlands.Archimedean.HarishChandraPair
