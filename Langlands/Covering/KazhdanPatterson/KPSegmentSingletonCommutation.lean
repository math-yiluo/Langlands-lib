import Langlands.Covering.KazhdanPatterson.KPSegmentSeparatedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakBase
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductProof
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationProof
import Langlands.Covering.KazhdanPatterson.KPAdjacentCoarseFamily
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentTwist
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! # Commutation of separated segments of length one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
/-- The real determinant twist `π ↦ π ν ^ t` of genuine representations of the cover of
`GL_s(F)`, as a functor indexed by `t`. -/
local notation "𝒯[" s "]" => (letI := (D s).topology; kpRealPowerTwist (inl (𝒢 s))
  (projection (𝒢 s)) (D s).continuous_projection (projection_inl (𝒢 s)) ε)

omit [NeZero n] in
/-- Irreducibility passes along an isomorphism of genuine representations. -/
theorem kpGenuine_isIrreducible_of_iso {s : ℕ} {P Q : 𝓡 s}
    (e : letI := (D s).topology; P ≅ Q) (h : letI := (D s).topology; P.obj.IsIrreducible) :
    letI := (D s).topology; Q.obj.IsIrreducible := by
  let := (D s).topology
  exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) h

omit [NeZero n] in
/-- Two irreducible representations of one cover have the same weak class exactly when they are
weakly equivalent. -/
theorem kpWeakClassOf_eq_iff {s : ℕ} {x y : 𝓡 s}
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hy : letI := (D s).topology; y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy ↔
      letI := (D s).topology
      IsKPWeaklyEquivalent (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
        (projection_inl (𝒢 s)) n hn ε x y := by
  constructor
  · intro h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
  · intro h
    exact congrArg (Sigma.mk s) (Quotient.sound h)

omit [NeZero n] in
/-- Equal weak classes live on covers of the same rank. -/
theorem kpWeakClassOf_rank_eq {a b : ℕ} {x : 𝓡 a} {y : 𝓡 b}
    {hx : letI := (D a).topology; x.obj.IsIrreducible}
    {hy : letI := (D b).topology; y.obj.IsIrreducible}
    (h : kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy) : a = b :=
  congrArg Sigma.fst h

omit [NeZero n] in
/-- Isomorphic irreducible representations have the same weak class. -/
theorem kpWeakClassOf_eq_of_iso {s : ℕ} {x y : 𝓡 s}
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hy : letI := (D s).topology; y.obj.IsIrreducible) (e : letI := (D s).topology; x ≅ y) :
    kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy := by
  let := (D s).topology
  exact (kpWeakClassOf_eq_iff hx hy).mpr (isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ e)

omit [NeZero n] in
/-- A common real twist preserves equality of weak classes. -/
theorem kpWeakClassOf_realPowerTwist_congr {a b : ℕ} {x : 𝓡 a} {y : 𝓡 b}
    {hx : letI := (D a).topology; x.obj.IsIrreducible}
    {hy : letI := (D b).topology; y.obj.IsIrreducible}
    (h : kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy) (t : ℝ)
    (hxt : letI := (D a).topology; ((𝒯[a] t).obj x).obj.IsIrreducible)
    (hyt : letI := (D b).topology; ((𝒯[b] t).obj y).obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε ((𝒯[a] t).obj x) hxt =
      kpWeakClassOf hn K H c D ε ((𝒯[b] t).obj y) hyt := by
  obtain rfl := kpWeakClassOf_rank_eq h
  rw [kpWeakClassOf_eq_iff] at h ⊢
  let := (D a).topology
  exact h.realPowerTwist t

variable (hn hA K H c D ε) in
/-- Kaplan, Lapid and Zou, Proposition 6.10(1), in the language of `IsKPInducedProduct` and
weak classes: a product of two irreducible quasicuspidal genuine representations `x` and `y` is
irreducible unless `y` has the weak class of a real twist `x ν ^ s` (in particular `x` and `y`
live on covers of the same rank). -/
def KPCuspidalPairCriterionFor : Prop :=
  ∀ {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (x : 𝓡 a) (y : 𝓡 b)
    (_ : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible),
    (letI := (D a).topology; IsKPQuasicuspidal (𝒢 a) (D a) hn x.obj.representation) →
    (letI := (D b).topology; IsKPQuasicuspidal (𝒢 b) (D b) hn y.obj.representation) →
    ∀ (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (P : 𝓡 N),
      IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
        (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P →
      (letI := (D N).topology; P.obj.IsIrreducible) ∨
        ∃ (s : ℝ) (hxs : letI := (D a).topology; ((𝒯[a] s).obj x).obj.IsIrreducible),
          kpWeakClassOf hn K H c D ε ((𝒯[a] s).obj x) hxs = kpWeakClassOf hn K H c D ε y hy

variable (hn hA K H c D ε) in
/-- Part (1) of Kaplan, Lapid and Zou, Proposition 6.10, in the form of
`KPTwoCuspidalProductStatement` for the covers `(K s).pointwiseMul (determinantTwist H c)`: a
product of two irreducible quasicuspidal genuine representations of covers of different ranks is
irreducible; on covers of the same rank it is irreducible unless the second factor is weakly
equivalent to a real twist of the first. -/
def KPTwoCuspidalProductFor : Prop :=
  (∀ (r₁ r₂ : ℕ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ ≠ r₂ →
    ∀ (ρ₁ : 𝓡 r₁) (ρ₂ : 𝓡 r₂),
    (letI := (D r₁).topology; ρ₁.obj.IsIrreducible) →
    (letI := (D r₂).topology; ρ₂.obj.IsIrreducible) →
    (letI := (D r₁).topology; IsKPQuasicuspidal (𝒢 r₁) (D r₁) hn ρ₁.obj.representation) →
    (letI := (D r₂).topology; IsKPQuasicuspidal (𝒢 r₂) (D r₂) hn ρ₂.obj.representation) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (Shahidi.twoBlocks r₁ r₂ h₁ h₂)
          (fun i => K ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).size i)) H c)
          (𝒢 (r₁ + r₂)) (MonoidHom.id (rootsOfUnity n F))
          ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).leviEmbedding F))
      (ω : Subgroup.center (𝒢 (r₁ + r₂)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (r₁ + r₂)) (D (r₁ + r₂)).topology ε
        (Shahidi.twoBlocks r₁ r₂ h₁ h₂)),
      IsGenuineMetaplecticTensorProduct (Shahidi.twoBlocks r₁ r₂ h₁ h₂) n (𝒢 (r₁ + r₂)) hn
        (D (r₁ + r₂)) ε (fun i => K ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).size i)) H c m hA
        (fun i => D ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => 𝓡 s) h₁ h₂ ρ₁ ρ₂) ω τ →
      letI := (D (r₁ + r₂)).topology;
      ((kpNormalizedInduction (𝒢 (r₁ + r₂)) (D (r₁ + r₂)) hn ε
        (Shahidi.twoBlocks r₁ r₂ h₁ h₂)).obj τ).obj.IsIrreducible) ∧
  (∀ (r : ℕ) (h : 0 < r) (ρ₁ ρ₂ : 𝓡 r),
    (letI := (D r).topology; ρ₁.obj.IsIrreducible) →
    (letI := (D r).topology; ρ₂.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal (𝒢 r) (D r) hn ρ₁.obj.representation) →
    (letI := (D r).topology; IsKPQuasicuspidal (𝒢 r) (D r) hn ρ₂.obj.representation) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (Shahidi.twoBlocks r r h h)
          (fun i => K ((Shahidi.twoBlocks r r h h).size i)) H c)
          (𝒢 (r + r)) (MonoidHom.id (rootsOfUnity n F))
          ((Shahidi.twoBlocks r r h h).leviEmbedding F))
      (ω : Subgroup.center (𝒢 (r + r)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (r + r)) (D (r + r)).topology ε
        (Shahidi.twoBlocks r r h h)),
      IsGenuineMetaplecticTensorProduct (Shahidi.twoBlocks r r h h) n (𝒢 (r + r)) hn
        (D (r + r)) ε (fun i => K ((Shahidi.twoBlocks r r h h).size i)) H c m hA
        (fun i => D ((Shahidi.twoBlocks r r h h).size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => 𝓡 s) h h ρ₁ ρ₂) ω τ →
      (letI := (D (r + r)).topology;
        ((kpNormalizedInduction (𝒢 (r + r)) (D (r + r)) hn ε
          (Shahidi.twoBlocks r r h h)).obj τ).obj.IsIrreducible) ∨
      ∃ s : ℝ, letI := (D r).topology;
        IsKPWeaklyEquivalent (inl (𝒢 r)) (projection (𝒢 r)) (D r).continuous_projection
          (projection_inl (𝒢 r)) n hn ε ((𝒯[r] s).obj ρ₁) ρ₂)

omit [NeZero n] in
/-- `KPTwoCuspidalProductFor` gives the criterion `KPCuspidalPairCriterionFor`. -/
theorem KPTwoCuspidalProductFor.pairCriterion (hT : KPTwoCuspidalProductFor hn hA K H c D ε) :
    KPCuspidalPairCriterionFor hn hA K H c D ε := by
  intro N a b ha hb h x y hx hy qx qy ω P hP
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  subst h
  by_cases hab : a = b
  · subst hab
    rcases hT.2 a ha x y hx hy qx qy m ω τ hτ with hirr | ⟨s, hs⟩
    · exact Or.inl (kpGenuine_isIrreducible_of_iso e hirr)
    · have hxs : letI := (D a).topology; ((𝒯[a] s).obj x).obj.IsIrreducible := by
        let := (D a).topology
        exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hx
      exact Or.inr ⟨s, hxs, (kpWeakClassOf_eq_iff hxs hy).mpr hs⟩
  · exact Or.inl (kpGenuine_isIrreducible_of_iso e (hT.1 a b ha hb hab x y hx hy qx qy m ω τ hτ))

omit [NeZero n] in
/-- On the line of an irreducible quasicuspidal `x` with reducibility exponent `s₀`: if a product
of `x` and an irreducible quasicuspidal `y` is reducible, then `y` has the weak class of
`x ν ^ s₀` or of `x ν ^ (-s₀)`. -/
theorem KPCuspidalPairCriterionFor.eq_twist_of_not_isIrreducible
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (qx : letI := (D a).topology; IsKPQuasicuspidal (𝒢 a) (D a) hn x.obj.representation)
    (qy : letI := (D b).topology; IsKPQuasicuspidal (𝒢 b) (D b) hn y.obj.representation)
    {s₀ : ℝ} (hs₀ : IsKPReducibilityExponent hn hA K H c D ε ha x s₀)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P)
    (hred : ¬ (letI := (D N).topology; P.obj.IsIrreducible))
    (hxp : letI := (D a).topology; ((𝒯[a] s₀).obj x).obj.IsIrreducible)
    (hxm : letI := (D a).topology; ((𝒯[a] (-s₀)).obj x).obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε y hy = kpWeakClassOf hn K H c D ε ((𝒯[a] s₀).obj x) hxp ∨
      kpWeakClassOf hn K H c D ε y hy = kpWeakClassOf hn K H c D ε ((𝒯[a] (-s₀)).obj x) hxm := by
  rcases hpair ha hb h x y hx hy qx qy ω P hP with hirr | ⟨s, hxs, hs⟩
  · exact absurd hirr hred
  obtain rfl := kpWeakClassOf_rank_eq hs
  have hw := (kpWeakClassOf_eq_iff hxs hy).mp hs
  subst h
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  let := (D a).topology
  have hτ' : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair a a ha ha rfl) n (𝒢 (a + a)) hn
      (D (a + a)) ε (fun i => K ((BlockShape.ofPair a a ha ha rfl).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair a a ha ha rfl).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha ha rfl x ((𝒯[a] s).obj x)) ω τ := by
    refine IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn (D (a + a)) ε _
      H c m hA _ Nat.zero_lt_two ?_ hτ
    intro i
    fin_cases i
    · show letI := (D a).topology; IsKPWeaklyEquivalent (inl (𝒢 a)) (projection (𝒢 a))
        (D a).continuous_projection (projection_inl (𝒢 a)) n hn ε x x
      exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (Iso.refl x)
    · show letI := (D a).topology; IsKPWeaklyEquivalent (inl (𝒢 a)) (projection (𝒢 a))
        (D a).continuous_projection (projection_inl (𝒢 a)) n hn ε y ((𝒯[a] s).obj x)
      exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).symm hw
  have hiff := hs₀.2 m s ω τ hτ'
  have hred' : ¬ (letI := (D (a + a)).topology;
      ((kpNormalizedInduction (𝒢 (a + a)) (D (a + a)) hn ε
        (BlockShape.ofPair a a ha ha rfl)).obj τ).obj.IsIrreducible) :=
    fun hI => hred (kpGenuine_isIrreducible_of_iso e hI)
  rcases hiff.mp hred' with rfl | rfl
  · exact Or.inl hs.symm
  · exact Or.inr hs.symm

variable (hn hA K H c D ε) in
/-- Kaplan, Lapid and Zou, consequence of the Jordan–Hölder comparison of Proposition 5.2(5)
for irreducible products: an irreducible product of genuine factors along a block shape is
isomorphic to the product of the factors in the reversed order, for the same central
character. This is the form of `KPIrreducibleProductCommutationStatement` for the covers
`(K s).pointwiseMul (determinantTwist H c)`. -/
def KPIrreducibleProductCommutationFor : Prop :=
  ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length, 𝓡 (B.size i)),
    (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (m' : NormalizedTwoCocycle.MapData
        (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c)
        (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.reverse.leviEmbedding F))
      (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
      (τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B.reverse),
      IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
      IsGenuineMetaplecticTensorProduct B.reverse n (𝒢 r) hn (D r) ε
        (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
        (fun i => π i.rev) ω τ' →
      letI := (D r).topology
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj.IsIrreducible →
      Nonempty ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ ≅
        (kpNormalizedInduction (𝒢 r) (D r) hn ε B.reverse).obj τ')

omit [NeZero n] in
/-- `KPIrreducibleProductCommutationFor` for two irreducible factors, in the language of
`IsKPInducedProduct`: if a product `P` of `(x, y)` is irreducible and `Q` is a product of
`(y, x)` at the same central character, then `P ≅ Q`. -/
theorem KPIrreducibleProductCommutationFor.pair
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (h' : b + a = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P Q : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha h' y x) ω Q)
    (hirr : letI := (D N).topology; P.obj.IsIrreducible) :
    Nonempty (letI := (D N).topology; P ≅ Q) := by
  obtain ⟨m, τ, hτ, ⟨eP⟩⟩ := hP
  have hQ' := hQ.of_shape_eq (BlockShape.ofPair_reverse a b ha hb h h').symm Nat.zero_lt_two
    (blockPairFamily_rev_heq (T := fun s => 𝓡 s) ha hb h h' x y)
  obtain ⟨m', τ', hτ', ⟨eQ⟩⟩ := hQ'
  let := (D N).topology
  have hσ : ∀ i, letI := (D ((BlockShape.ofPair a b ha hb h).size i)).topology
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [hx, hy]
  exact ⟨eP.symm ≪≫ (hcomm N _ Nat.zero_lt_two _ hσ m m' ω τ τ' hτ hτ'
    (kpGenuine_isIrreducible_of_iso eP.symm hirr)).some ≪≫ eQ⟩

omit [NeZero n] in
/-- Weak equivalence preserves irreducibility. -/
theorem kpGenuine_isIrreducible_of_isKPWeaklyEquivalent {s : ℕ} {x y : 𝓡 s}
    (h : letI := (D s).topology
      IsKPWeaklyEquivalent (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
        (projection_inl (𝒢 s)) n hn ε x y)
    (hx : letI := (D s).topology; x.obj.IsIrreducible) :
    letI := (D s).topology; y.obj.IsIrreducible := by
  let := (D s).topology
  obtain ⟨χ, hχ, ⟨e⟩⟩ := h
  refine kpGenuine_isIrreducible_of_iso e ?_
  exact (SmoothRep.isIrreducible_twist_iff (kpDeterminantCharacter (projection (𝒢 s)) χ)
    (isOpen_ker_kpDeterminantCharacter (projection (𝒢 s)) (D s).continuous_projection n hn χ hχ)
    x.obj).mpr hx

omit [NeZero n] in
/-- Transport along an equality of ranks keeps the weak class. -/
theorem kpWeakClassOf_rankCastRep {s t : ℕ} (h : s = t) {x : 𝓡 s}
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hx' : letI := (D t).topology; (rankCastRep K H c ε D h x).obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε (rankCastRep K H c ε D h x) hx' =
      kpWeakClassOf hn K H c D ε x hx := by
  subst h
  rfl

omit [NeZero n] in
/-- Transport along an equality of ranks keeps quasicuspidality. -/
theorem isKPQuasicuspidal_rankCastRep {s t : ℕ} (h : s = t) {x : 𝓡 s}
    (hx : letI := (D s).topology; IsKPQuasicuspidal (𝒢 s) (D s) hn x.obj.representation) :
    letI := (D t).topology
    IsKPQuasicuspidal (𝒢 t) (D t) hn (rankCastRep K H c ε D h x).obj.representation := by
  subst h
  exact hx

omit [NeZero n] in
/-- Transport along an equality of ranks keeps reducibility exponents. -/
theorem isKPReducibilityExponent_rankCastRep {s t : ℕ} (h : s = t) {hs : 0 < s} (ht : 0 < t)
    {x : 𝓡 s} {s₀ : ℝ} (hx : IsKPReducibilityExponent hn hA K H c D ε hs x s₀) :
    IsKPReducibilityExponent hn hA K H c D ε ht (rankCastRep K H c ε D h x) s₀ := by
  subst h
  exact hx

omit [NeZero n] in
/-- A family over a block shape equal to the one-block shape whose entries are all
heterogeneously equal to `π` is heterogeneously equal to the constant family `(π)`. -/
theorem heq_const_of_eq_oneBlock {d : ℕ} (hd : 0 < d) {S : BlockShape d}
    (hS : S = oneBlock d hd) (α : ∀ i : Fin S.length, 𝓡 (S.size i)) (π : 𝓡 d)
    (h : ∀ i, HEq (α i) π) : HEq α (fun _ : Fin 1 => π) := by
  subst hS
  exact heq_of_eq (funext fun i => eq_of_heq (h i))

/-- A product of the one-term family `(π)` along the one-block shape, at any central
character, is weakly equivalent to `π`. -/
theorem KPProductCalculus.isKPWeaklyEquivalent_of_oneBlock
    (hcalc : KPProductCalculus hn hA K H c D ε) {d : ℕ} (hd : 0 < d) {π : 𝓡 d}
    (hπ : letI := (D d).topology; π.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 d).Extension →* ℂˣ} {P : 𝓡 d}
    (hP : IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => π) ω P) :
    letI := (D d).topology
    IsKPWeaklyEquivalent (inl (𝒢 d)) (projection (𝒢 d)) (D d).continuous_projection
      (projection_inl (𝒢 d)) n hn ε π P := by
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  obtain ⟨ω', hω'⟩ := exists_centralCharacter_of_irreducible_genuine π hπ
  obtain ⟨m₁, hm₁⟩ := hcalc.mapData d hd (oneBlock d hd)
  obtain ⟨m', τ', hτ', ⟨e'⟩⟩ :=
    hcalc.oneBlockProduct.isKPInducedProduct_self hd m₁ hm₁ hπ (fun z v => hω' z v)
  let := (D d).topology
  have hrefl : KPBlockwiseWeaklyEquivalent hn K H c D ε (oneBlock d hd) (fun _ => π)
      (fun _ => π) := fun _ => (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).refl π
  have hw := kpInduced_weaklyEquivalent_of_weakBlockEquivalence hn hA K H c D ε (oneBlock d hd)
    Nat.one_pos hrefl (fun _ => hπ) hd hcalc.skew hcalc.radical hcalc.torus m' m ω' ω τ' τ hτ' hτ
  have h₁ := isKPWeaklyEquivalent_of_iso (inl (𝒢 d)) (projection (𝒢 d))
    (D d).continuous_projection (projection_inl (𝒢 d)) n hn ε e'.symm
  have h₂ := isKPWeaklyEquivalent_of_iso (inl (𝒢 d)) (projection (𝒢 d))
    (D d).continuous_projection (projection_inl (𝒢 d)) n hn ε e
  exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).trans h₁
    ((isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).trans hw h₂)

/-- An irreducible socle `Z` of a product `I` of the one-term family `(π)` along the one-block
shape is weakly equivalent to `π`. -/
theorem KPProductCalculus.isKPWeaklyEquivalent_of_oneBlock_socle
    (hcalc : KPProductCalculus hn hA K H c D ε) {d : ℕ} (hd : 0 < d) {π : 𝓡 d}
    (hπ : letI := (D d).topology; π.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 d).Extension →* ℂˣ} {I Z : 𝓡 d}
    (hP : IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => π) ω I)
    (hsoc : letI := (D d).topology
      IsIrreducibleSocle I.obj.representation Z.obj.representation) :
    letI := (D d).topology
    IsKPWeaklyEquivalent (inl (𝒢 d)) (projection (𝒢 d)) (D d).continuous_projection
      (projection_inl (𝒢 d)) n hn ε π Z := by
  have hw := hcalc.isKPWeaklyEquivalent_of_oneBlock hd hπ hP
  have hI := kpGenuine_isIrreducible_of_isKPWeaklyEquivalent hw hπ
  let := (D d).topology
  obtain ⟨e⟩ := hsoc.nonempty_equiv_of_subrepresentation hI
    (Representation.IntertwiningMap.id _) fun _ _ hv => hv
  exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).trans hw
    (isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (ObjectProperty.isoMk _ (SmoothRep.mkIso e)))

omit [NeZero n] in
/-- A segment with one position has degree equal to its rank. -/
theorem KPCuspidalSegment.rank_eq_degree_of_length_eq_one
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (h : Δ.val.length = 1) :
    Δ.val.rank = Δ.val.degree := by
  show Δ.val.rank = Δ.val.length * Δ.val.rank
  rw [h, one_mul]

/-- The representation `Z(Δ)_ω` of a segment `Δ = [a, a]_ρ` with one position is weakly
equivalent to `ρν_ρ^a`, transported to the rank `deg Δ`. -/
theorem KPProductCalculus.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (h : Δ.val.length = 1) {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {Z : 𝓡 Δ.val.degree} (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl (𝒢 Δ.val.degree)) (projection (𝒢 Δ.val.degree))
      (D Δ.val.degree).continuous_projection (projection_inl (𝒢 Δ.val.degree)) n hn ε
      (rankCastRep K H c ε D (Δ.rank_eq_degree_of_length_eq_one h) (Δ.val.member 0)) Z := by
  have hrd := Δ.rank_eq_degree_of_length_eq_one h
  have hπ := rankCastRep_isIrreducible K H c ε D hrd _
    (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1)
  have hS : Δ.val.shape = oneBlock Δ.val.degree Δ.val.degree_pos :=
    BlockShape.ext_of_size h fun _ => hrd
  have hα : HEq Δ.val.factors
      (fun _ : Fin 1 => rankCastRep K H c ε D hrd (Δ.val.member 0)) := by
    refine heq_const_of_eq_oneBlock Δ.val.degree_pos hS _ _ fun i => ?_
    have hi : (i : ℕ) = 0 := by
      have := i.isLt
      change (i : ℕ) < Δ.val.length at this
      omega
    exact (heq_of_eq ((KPSegment.factors_apply Δ.val i).trans
      (congrArg Δ.val.member hi))).trans (heq_rankCastRep K H c ε D hrd _).symm
  exact hcalc.isKPWeaklyEquivalent_of_oneBlock_socle Δ.val.degree_pos hπ
    ((IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct
      hZ.choose_spec.choose_spec.1).of_shape_eq hS Nat.one_pos hα) hZ.choose_spec.choose_spec.2

omit [NeZero n] in
/-- The real twist `(ρν_ρ^a) ν ^ t`, with `t = s k` for the exponent `s` of `ν_ρ = ν ^ s`, of
the first member of a cuspidal segment `[a, b]_ρ` has the weak class of `ρν_ρ^{a+k}`. -/
theorem KPCuspidalSegment.kpWeakClassOf_twist_member_zero
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ) {t : ℝ}
    (ht : t = Δ.val.exponent * k)
    (hirr : letI := (D Δ.val.rank).topology
      ((𝒯[Δ.val.rank] t).obj (Δ.val.member 0)).obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε ((𝒯[Δ.val.rank] t).obj (Δ.val.member 0)) hirr =
      Δ.weakClassAt (Δ.val.start + k) := by
  subst ht
  let := (D Δ.val.rank).topology
  have hirr' : ((𝒯[Δ.val.rank] (Δ.val.exponent * k +
      Δ.val.exponent * ((Δ.val.start : ℝ) + ((0 : ℕ) : ℝ)))).obj Δ.val.base).obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr Δ.property.1.1
  refine (kpWeakClassOf_eq_of_iso hirr hirr'
    (kpRealPowerTwistAddIso _ _ _ _ _ _ _ Δ.val.base)).trans ?_
  unfold KPCuspidalSegment.weakClassAt KPCuspidalSegment.memberWeakClass
  apply kpWeakClassOf_eq_of_eq
  simp only [KPSegment.member, KPCuspidalSegment.interval]
  congr 2
  push_cast
  ring

/-- Let `Δ₁ = [a₁, a₁]_ρ₁` and `Δ₂ = [a₂, a₂]_ρ₂` have one position each, such that `ρ₂ν_{ρ₂}^{a₂}`
has neither the weak class of `ρ₁ν_{ρ₁}^{a₁+1}` nor that of `ρ₁ν_{ρ₁}^{a₁-1}`. A product of
`Z(Δ₁)` and `Z(Δ₂)`, in this order, is irreducible. -/
theorem KPProductCalculus.isIrreducible_of_ne_adjacent_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h₁ : Δ₁.val.length = 1)
    (h₂ : Δ₂.val.length = 1)
    (hadj : ∀ x : ℤ, (x = Δ₁.val.start + 1 ∨ x = Δ₁.val.start + -1) →
      Δ₂.weakClassAt Δ₂.val.start ≠ Δ₁.weakClassAt x)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω P) :
    letI := (D N).topology; P.obj.IsIrreducible := by
  by_contra hred
  have hrd₁ := Δ₁.rank_eq_degree_of_length_eq_one h₁
  have hrd₂ := Δ₂.rank_eq_degree_of_length_eq_one h₂
  have hm₁ := KPSegment.member_isIrreducible Δ₁.val 0 Δ₁.property.1.1
  have hm₂ := KPSegment.member_isIrreducible Δ₂.val 0 Δ₂.property.1.1
  have hπ₁ := rankCastRep_isIrreducible K H c ε D hrd₁ _ hm₁
  have hπ₂ := rankCastRep_isIrreducible K H c ε D hrd₂ _ hm₂
  have hw₁ := hcalc.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one Δ₁ h₁ hZ₁
  have hw₂ := hcalc.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one Δ₂ h₂ hZ₂
  have hP' : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h
        (rankCastRep K H c ε D hrd₁ (Δ₁.val.member 0))
        (rankCastRep K H c ε D hrd₂ (Δ₂.val.member 0))) ω P := by
    obtain ⟨m, τ, hτ, e⟩ := hP
    refine ⟨m, τ, IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn (D N) ε _
      H c m hA _ Nat.zero_lt_two ?_ hτ, e⟩
    intro i
    fin_cases i
    · show letI := (D Δ₁.val.degree).topology
        IsKPWeaklyEquivalent (inl (𝒢 Δ₁.val.degree)) (projection (𝒢 Δ₁.val.degree))
          (D Δ₁.val.degree).continuous_projection (projection_inl (𝒢 Δ₁.val.degree)) n hn ε
          Z₁ (rankCastRep K H c ε D hrd₁ (Δ₁.val.member 0))
      let := (D Δ₁.val.degree).topology
      exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).symm hw₁
    · show letI := (D Δ₂.val.degree).topology
        IsKPWeaklyEquivalent (inl (𝒢 Δ₂.val.degree)) (projection (𝒢 Δ₂.val.degree))
          (D Δ₂.val.degree).continuous_projection (projection_inl (𝒢 Δ₂.val.degree)) n hn ε
          Z₂ (rankCastRep K H c ε D hrd₂ (Δ₂.val.member 0))
      let := (D Δ₂.val.degree).topology
      exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).symm hw₂
  have q₁ := isKPQuasicuspidal_rankCastRep (hn := hn) (K := K) (H := H) (c := c) (D := D)
    (ε := ε) hrd₁ (KPSegment.member_quasicuspidal hn Δ₁.val Δ₁.property.1.2 0)
  have q₂ := isKPQuasicuspidal_rankCastRep (hn := hn) (K := K) (H := H) (c := c) (D := D)
    (ε := ε) hrd₂ (KPSegment.member_quasicuspidal hn Δ₂.val Δ₂.property.1.2 0)
  have hs₀ := isKPReducibilityExponent_rankCastRep hrd₁ Δ₁.val.degree_pos
    (Δ₁.property.2.realPowerTwist (Δ₁.val.exponent * ((Δ₁.val.start : ℝ) + ((0 : ℕ) : ℝ))))
  have hxp : letI := (D Δ₁.val.degree).topology
      ((𝒯[Δ₁.val.degree] Δ₁.val.exponent).obj
        (rankCastRep K H c ε D hrd₁ (Δ₁.val.member 0))).obj.IsIrreducible := by
    let := (D Δ₁.val.degree).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hπ₁
  have hxm : letI := (D Δ₁.val.degree).topology
      ((𝒯[Δ₁.val.degree] (-Δ₁.val.exponent)).obj
        (rankCastRep K H c ε D hrd₁ (Δ₁.val.member 0))).obj.IsIrreducible := by
    let := (D Δ₁.val.degree).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hπ₁
  have hyp : letI := (D Δ₁.val.rank).topology
      ((𝒯[Δ₁.val.rank] Δ₁.val.exponent).obj (Δ₁.val.member 0)).obj.IsIrreducible := by
    let := (D Δ₁.val.rank).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hm₁
  have hym : letI := (D Δ₁.val.rank).topology
      ((𝒯[Δ₁.val.rank] (-Δ₁.val.exponent)).obj (Δ₁.val.member 0)).obj.IsIrreducible := by
    let := (D Δ₁.val.rank).topology
    exact (kpRealPowerTwist_isIrreducible_iff _ _ _ _ _ _ _).mpr hm₁
  have hc₁ := kpWeakClassOf_rankCastRep (hn := hn) hrd₁ hm₁ hπ₁
  have hc₂ : kpWeakClassOf hn K H c D ε _ hπ₂ = Δ₂.weakClassAt Δ₂.val.start := by
    rw [kpWeakClassOf_rankCastRep hrd₂ hm₂ hπ₂]
    have := Δ₂.memberWeakClass_eq_weakClassAt 0
    simp only [Nat.cast_zero, add_zero] at this
    exact this
  rcases hpair.eq_twist_of_not_isIrreducible Δ₁.val.degree_pos Δ₂.val.degree_pos h hπ₁ hπ₂ q₁ q₂
    hs₀ hP' hred hxp hxm with hc | hc
  · refine hadj (Δ₁.val.start + 1) (Or.inl rfl) ?_
    rw [← hc₂, hc, kpWeakClassOf_realPowerTwist_congr hc₁ _ hxp hyp]
    exact Δ₁.kpWeakClassOf_twist_member_zero 1 (by simp) hyp
  · refine hadj (Δ₁.val.start + -1) (Or.inr rfl) ?_
    rw [← hc₂, hc, kpWeakClassOf_realPowerTwist_congr hc₁ _ hxm hym]
    exact Δ₁.kpWeakClassOf_twist_member_zero (-1) (by simp) hym

/-- Let `Δ₁` and `Δ₂` have one position each, with `Δ₂` separated from `Δ₁`. A product of
`Z(Δ₁)` and `Z(Δ₂)`, in this order, is irreducible. -/
theorem KPProductCalculus.isIrreducible_of_isSeparatedFrom_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h₁ : Δ₁.val.length = 1)
    (h₂ : Δ₂.val.length = 1) (hsep : Δ₁.IsSeparatedFrom Δ₂)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω P) :
    letI := (D N).topology; P.obj.IsIrreducible :=
  hcalc.isIrreducible_of_ne_adjacent_of_length_eq_one hpair h₁ h₂
    (fun x hx => hsep x Δ₂.val.start (by omega) (by omega) le_rfl (by omega)) hZ₁ hZ₂ h hP

/-- Cuspidal segments with one position each commute when neither member has the weak class of a
neighbour `ρν_ρ^{x±1}` of the other (`ρν_ρ^x` its member). -/
theorem KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h₁ : Δ₁.val.length = 1)
    (h₂ : Δ₂.val.length = 1)
    (hadj₁ : ∀ x : ℤ, (x = Δ₁.val.start + 1 ∨ x = Δ₁.val.start + -1) →
      Δ₂.weakClassAt Δ₂.val.start ≠ Δ₁.weakClassAt x)
    (hadj₂ : ∀ x : ℤ, (x = Δ₂.val.start + 1 ∨ x = Δ₂.val.start + -1) →
      Δ₁.weakClassAt Δ₁.val.start ≠ Δ₂.weakClassAt x) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  have hirr₁₂ := hcalc.isIrreducible_of_ne_adjacent_of_length_eq_one hpair h₁ h₂ hadj₁
    hZ₁ hZ₂ h hP₁₂
  have hirr₂₁ := hcalc.isIrreducible_of_ne_adjacent_of_length_eq_one hpair h₂ h₁ hadj₂
    hZ₂ hZ₁ h' hP₂₁
  exact ⟨hirr₁₂, hirr₂₁, hcomm.pair _ _ h h' hZ₁.isIrreducible hZ₂.isIrreducible hP₁₂ hP₂₁
    hirr₁₂⟩

/-- Separated cuspidal segments with one position each commute
(the hypothesis `hbase` of `KPProductCalculus.segmentsCommute_of_areSeparated`). -/
theorem KPProductCalculus.segmentsCommute_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h₁ : Δ₁.val.length = 1)
    (h₂ : Δ₂.val.length = 1) (hsep : Δ₁.AreSeparated Δ₂) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  have hirr₁₂ := hcalc.isIrreducible_of_isSeparatedFrom_of_length_eq_one hpair h₁ h₂ hsep.1
    hZ₁ hZ₂ h hP₁₂
  have hirr₂₁ := hcalc.isIrreducible_of_isSeparatedFrom_of_length_eq_one hpair h₂ h₁ hsep.2
    hZ₂ hZ₁ h' hP₂₁
  exact ⟨hirr₁₂, hirr₂₁, hcomm.pair _ _ h h' hZ₁.isIrreducible hZ₂.isIrreducible hP₁₂ hP₂₁
    hirr₁₂⟩

/-- Separated cuspidal segments of equal rank commute: the induction of
`KPProductCalculus.segmentsCommute_of_areSeparated` with its base case supplied by
`KPProductCalculus.segmentsCommute_of_length_eq_one`. -/
theorem KPProductCalculus.segmentsCommute_of_areSeparated_of_pairCriterion
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hsep : Δ₁.AreSeparated Δ₂) : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ :=
  hcalc.segmentsCommute_of_areSeparated hcrit hfac hrev hex
    (fun _ _ h₁ h₂ _ hsep' => hcalc.segmentsCommute_of_length_eq_one hpair hcomm h₁ h₂ hsep')
    Δ₁ Δ₂ hrank hsep

end Calculus

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- For the Kazhdan–Patterson covers, irreducible products commute
(`kpIrreducibleProductCommutation`). -/
theorem kpIrreducibleProductCommutationFor :
    KPIrreducibleProductCommutationFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε :=
  kpIrreducibleProductCommutation F n hζ hn hA H hH c hc ψ hψ D ε

include hH hψ in
/-- For the Kazhdan–Patterson covers, products of two irreducible quasicuspidal representations
satisfy part (1) of Kaplan, Lapid and Zou, Proposition 6.10 (`kpTwoCuspidalProduct`). -/
theorem kpTwoCuspidalProductFor :
    KPTwoCuspidalProductFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε := by
  have h := kpTwoCuspidalProduct F n hζ hn hA H hH c hc ψ hψ D ε
  exact ⟨h.1, h.2.1⟩

include hH hψ in
/-- For the Kazhdan–Patterson covers, products of two irreducible quasicuspidal representations
satisfy `KPCuspidalPairCriterionFor`. -/
theorem kpCuspidalPairCriterionFor :
    KPCuspidalPairCriterionFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε :=
  (kpTwoCuspidalProductFor hζ H hH hn hA c hc ψ hψ D ε).pairCriterion

end Family

end Langlands.KazhdanPatterson
