import Langlands.Global.ArthurTruncationConstantTerm
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Endoscopy.RationalPullbackProof

/-! # Transport of one rational coset space and its radical integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme Global AdelicGroupPoints ArthurTruncation RationalPullback

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "P[" J "]" => Standard.parabolicHom i ν J
local notation "N[" J "]" => SubgroupFunctor.range (Standard.unipotentHom i ν J)

/-- The map on the argument (the inverse twist) takes the subgroups at `J`
to those at `J'`. Both equalities are on all test schemes. -/
structure MatchesPair (e : G ≅ G) (J J' : Set (characterLattice T)) : Prop where
  parabolic : (SubgroupFunctor.range P[J']).comap e.hom = SubgroupFunctor.range P[J]
  radical : (N[J']).comap e.hom = N[J]

/-- Triviality of the multiplier on the actual adelic radical. -/
def TrivialOnRadical (ω : A →* Circle) (J : Set (characterLattice T)) : Prop :=
  ∀ n ∈ AdelicSubgroupPoints.adelicPoints F G (N[J]), ω n = 1

/-- The pointwise MW action with the rational lift removed. Here `b` maps
the argument, so the automorphism in the twisted chart is `b.symm`. -/
def weighted {H : Type u} [Group H] (b : H ≃* H) (ω : H →* Circle) (a : H)
    (φ : H → ℂ) (x : H) : ℂ := (ω (b (x * a)) : ℂ) * φ (b (x * a))

variable [LocallyOfFiniteType G.X.hom]

/-- Image of cosets by `b`, and the convergent change of variables in the
mass-one constant term. The right translate `a` is arbitrary. -/
def TransportsPair (b : A ≃ₜ* A) (J J' : Set (characterLattice T)) : Prop :=
  (∃ c : ParabolicRationalCosets F P[J] ≃ ParabolicRationalCosets F P[J'],
    ∀ (δ δ' : Γ), δ'.val = b δ.val → c (Quotient.mk _ δ) = Quotient.mk _ δ') ∧
  ∀ (ω : A →* Circle), Continuous ω → (∀ g ∈ Γ, ω g = 1) → TrivialOnRadical i ν ω J' →
    ∀ (φ : A → ℂ), IsLocallyBoundedInvariant Γ φ → ∀ (a x : A),
      HasConstantTerm F i ν J (weighted b.toMulEquiv ω a φ) x ∧
      HasConstantTerm F i ν J' φ (b (x * a)) ∧
      constantTerm F i ν J (weighted b.toMulEquiv ω a φ) x =
        (ω (b (x * a)) : ℂ) * constantTerm F i ν J' φ (b (x * a))

/-- Transport from a group-scheme automorphism on one matched pair of standard indices. -/
def PairTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T},
    IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
    ∀ e : G ≅ G, (∀ x, adelicPointsIso F e x ∈ rationalSubgroup F G ↔ x ∈ rationalSubgroup F G) ∧
      ∀ J J' : Set (characterLattice T), J ⊆ simpleRelativeRoots i ν → J' ⊆ simpleRelativeRoots i ν →
        MatchesPair i ν e J J' → TransportsPair i ν (adelicPointsIso F e) J J'

end Langlands.Endoscopy.Truncation
