import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Representation.Category.Twist

/-! # Equality of reducibility exponents with a common tensor witness -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uF uA uG uV

section RealTwist

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {G : Type uG} [Group G] [TopologicalSpace G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F) (hp : Continuous p)
  (hpι : ∀ a, p (ι a) = 1) (e : ℕ) (he : (e : F) ≠ 0) (ε : FaithfulCoefficientCharacter A)
  {V W : GenuineSmoothRep.{uA, uG, uV} ι ε}

/-- Weak equivalence is preserved by twisting both sides by the same real determinant power. -/
theorem isKPWeaklyEquivalent_realPowerTwist (s : ℝ)
    (h : IsKPWeaklyEquivalent ι p hp hpι e he ε V W) :
    IsKPWeaklyEquivalent ι p hp hpι e he ε
      ((kpRealPowerTwist ι p hp hpι ε s).obj V) ((kpRealPowerTwist ι p hp hpι ε s).obj W) := by
  obtain ⟨χ, hχ, ⟨f⟩⟩ := h
  let T := kpRealPowerTwist ι p hp hpι ε s
  let U := kpDeterminantTwist ι p hp hpι e he ε χ hχ
  have hrep : (U.obj (T.obj V)).obj.representation = (T.obj (U.obj V)).obj.representation := by
    change Langlands.twist (kpDeterminantCharacter p χ)
        (Langlands.twist (kpRealPowerCharacter p s) V.obj.representation) =
      Langlands.twist (kpRealPowerCharacter p s)
        (Langlands.twist (kpDeterminantCharacter p χ) V.obj.representation)
    rw [twist_twist, twist_twist, mul_comm (kpDeterminantCharacter p χ)]
  let comm : U.obj (T.obj V) ≅ T.obj (U.obj V) :=
    ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hrep))
  exact ⟨χ, hχ, ⟨comm ≪≫ T.mapIso f⟩⟩

end RealTwist

section Exponents

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => (fun r : ℕ => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))
private abbrev Rep (r : ℕ) := KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε

variable {r : ℕ} (hr : 0 < r)

local notation "B" => (Shahidi.twoBlocks r r hr hr)
local notation "σ" => (G (r + r))
local notation "κ" => (fun i : Fin (BlockShape.length B) => K (BlockShape.size B i))
local notation "Dᵢ" => (fun i : Fin (BlockShape.length B) => D (BlockShape.size B i))
local notation "Cmp" => (NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c)
  σ (MonoidHom.id (rootsOfUnity n F)) (BlockShape.leviEmbedding B F))
local notation "PowerTwist" => (kpRealPowerTwist (inl (G r)) (projection (G r))
  (LocalSplitData.continuous_projection (D r)) (projection_inl (G r)) ε)

/-- The pair made of a base and its twist at the specified real exponent. -/
def kpReducibilityPair (V : Rep K H c D ε r) (s : ℝ) :
    ∀ i : Fin (B).length, Rep K H c D ε ((B).size i) :=
  twoBlocksFamily (T := Rep K H c D ε) hr hr V
    (letI := (D r).topology; (PowerTwist s).obj V)

local notation "IsPair" => (IsGenuineMetaplecticTensorProduct B n σ hn (D (r + r)) ε
  κ H c)

/-- Weak equivalence of the bases gives weak equivalence in both positions of
the reducibility test. -/
theorem kpReducibilityPair_weaklyEquivalent (V W : Rep K H c D ε r) (s : ℝ)
    (hVW : letI := (D r).topology;
      IsKPWeaklyEquivalent (inl (G r)) (projection (G r)) (D r).continuous_projection
        (projection_inl (G r)) n hn ε V W) (i : Fin (B).length) :
    letI := (D ((B).size i)).topology
    IsKPWeaklyEquivalent (inl (G ((B).size i))) (projection (G ((B).size i)))
      (D ((B).size i)).continuous_projection (projection_inl (G ((B).size i))) n hn ε
      (kpReducibilityPair K H c D ε hr V s i) (kpReducibilityPair K H c D ε hr W s i) := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  have htw : IsKPWeaklyEquivalent (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) n hn ε ((PowerTwist s).obj V) ((PowerTwist s).obj W) :=
    isKPWeaklyEquivalent_realPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) n hn ε s hVW
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hVW
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact htw

private theorem kpReducibilityPair_reducible_iff (V : Rep K H c D ε r) {s₀ : ℝ}
    (hV : IsKPReducibilityExponent hn hA K H c D ε hr V s₀) (m : Cmp) (s : ℝ)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D (r + r)).topology ε B)
    (hτ : IsPair m hA Dᵢ Nat.zero_lt_two (kpReducibilityPair K H c D ε hr V s) ω τ) :
    (¬ letI := (D (r + r)).topology;
      ((kpNormalizedInduction σ (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) ↔
      s = s₀ ∨ s = -s₀ :=
  hV.2 m s ω τ hτ

/-- A single Levi representation realizing both test pairs at the first
positive reducibility exponent forces the exponents to coincide. -/
theorem kpReducibilityExponent_eq_of_commonPairProduct
    (V W : Rep K H c D ε r) {s t : ℝ}
    (hV : IsKPReducibilityExponent hn hA K H c D ε hr V s)
    (hW : IsKPReducibilityExponent hn hA K H c D ε hr W t) (m : Cmp)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D (r + r)).topology ε B)
    (hτ : IsPair m hA Dᵢ Nat.zero_lt_two (kpReducibilityPair K H c D ε hr V s) ω τ)
    (hτ' : IsPair m hA Dᵢ Nat.zero_lt_two (kpReducibilityPair K H c D ε hr W s) ω τ) : s = t := by
  have hv := kpReducibilityPair_reducible_iff hn hA K H c D ε hr V hV m s ω τ hτ
  have hw := kpReducibilityPair_reducible_iff hn hA K H c D ε hr W hW m s ω τ hτ'
  rcases hw.mp (hv.mpr (Or.inl rfl)) with h | h
  · exact h
  · have hpos : 0 < -t := h ▸ hV.1
    exact (not_lt_of_ge (neg_neg_of_pos hW.1).le hpos).elim

end Exponents

end Langlands.KazhdanPatterson
