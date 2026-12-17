import Langlands.Endoscopy.Weighted.IntegralTwistClasses
import Langlands.Endoscopy.TwistedConjugacy

/-! # Rational component indices and the surviving double classes -/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy

universe u v w r c i
variable {G : Type u} {X : Type v} {Γ : Type w} {R : Type r} {C : Type c} {Y : Type i}
  [Group G] [Group Γ] [MulDistribMulAction Γ G] [Group R] [CommGroup C]

/-- Waldspurger's `Y_η`, using `I = Z_M^θ M_η`. -/
def twistLocus (Γ : Type w) [Group Γ] [MulDistribMulAction Γ G] (M I : Subgroup G) :
    Set G :=
  {y | y ∈ M ∧ ∀ γ : Γ, (γ • y)⁻¹ * y ∈ I}

/-- Representatives of `M(F) \ Y_η / I_η` on geometric points. -/
structure TwistRepresentatives (Γ : Type w) [Group Γ] [MulDistribMulAction Γ G]
    (M I : Subgroup G) (t : Y → G) : Prop where
  mem : ∀ i, t i ∈ twistLocus Γ M I
  covers : ∀ y ∈ twistLocus Γ M I, ∃ i, ∃ g ∈ M ⊓ fixedGroup Γ G,
    ∃ a ∈ I, y = g * t i * a
  separates : ∀ i j, ∀ g ∈ M ⊓ fixedGroup Γ G, ∀ a ∈ I, t j = g * t i * a → i = j

/-- The convention is `y η y⁻¹`. `U` tests integrality on rational points. -/
def twistSurvives (Γ : Type w) [Group Γ] [MulDistribMulAction Γ G]
    (B : TwistedSpace G X) (M : Subgroup G) (η : X) (U : Set X) (y : G) : Prop :=
  ∃ g ∈ M ⊓ fixedGroup Γ G, B.conj (g * y)⁻¹ η ∈ U

/-- Pull back the conjugated geometric subgroup to rational points. -/
def rationalTwistSubgroup (j : R →* G) (A : Subgroup G) (y : G) : Subgroup R :=
  (A.map (MulAut.conj y).toMonoidHom).comap j

/-- Restriction of the component map to the integral subgroup. -/
def integralComponentMap {I : Subgroup G} (K : Subgroup G) (q : I →* C) :
    I.subgroupOf K →* C :=
  q.comp ((K.subtype.comp (I.subgroupOf K).subtype).codRestrict I fun a => a.property)

/-- Local data at an integral conjugate `ξ` of `η`. `I` and `N` here
are the geometric subgroups at `ξ`. `K` is over the maximal unramified
extension, with action of a Frobenius lift `F`. -/
structure IntegralTwistModel (Γ : Type w) [Group Γ] [MulDistribMulAction Γ G]
    (B : TwistedSpace G X) (M I N K : Subgroup G) (ξ : X) (U : Set X)
    (C : Type c) [CommGroup C] where
  F : Γ
  φ : K ≃* K
  σ : C ≃* C
  q : I →* C
  connected : q.ker.map I.subtype = N
  frob : ∀ k : K, (φ k).val = F • k.val
  stable : ∀ γ : Γ, ∀ a : I, γ • a.val ∈ I
  equivariant : ∀ a : I, q ⟨F • a.val, stable F a⟩ = σ (q a)
  components : IntegralComponentData φ (I.subgroupOf K) (integralComponentMap K q) σ
  fixed : ∀ k : K, φ k = k → k.val ∈ fixedGroup Γ G
  defects : ∀ k : K, (F • k.val)⁻¹ * k.val ∈ I →
    ∀ γ : Γ, (γ • k.val)⁻¹ * k.val ∈ I
  integral : ∀ k : K, B.conj k.val⁻¹ ξ ∈ U
  support : ∀ a ∈ M, B.conj a⁻¹ ξ ∈ U → ∃ k ∈ K, ∃ b ∈ N, a = k * b

/-- The number of surviving double classes is the rational component
index at any surviving representative. -/
def SurvivingTwistsStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {Γ : Type w} {R : Type r} {C : Type c} {Y : Type i}
    [Group G] [Group Γ] [MulDistribMulAction Γ G] [Group R] [CommGroup C] [Finite C]
    (B : TwistedSpace G X) (j : R →* G) (M I N K : Subgroup G) (η : X)
    (U : Set X) (t : Y → G),
    Function.Injective j → j.range = fixedGroup Γ G →
    I ≤ M → I ≤ B.centralizer η → K ≤ M →
    TwistRepresentatives Γ M I t →
    (∀ a ∈ twistLocus Γ M I, B.conj a⁻¹ η ∈ U →
      Nonempty (IntegralTwistModel Γ B M (I.map (MulAut.conj a).toMonoidHom)
        (N.map (MulAut.conj a).toMonoidHom) K (B.conj a⁻¹ η) U C)) →
    let surviving := fun i => twistSurvives Γ B M η U (t i)
    Finite {i // surviving i} ∧
      ∀ i, surviving i → (rationalTwistSubgroup j N (t i)).relIndex
        (rationalTwistSubgroup j I (t i)) = Nat.card {l // surviving l}

end Langlands.Endoscopy.Weighted
