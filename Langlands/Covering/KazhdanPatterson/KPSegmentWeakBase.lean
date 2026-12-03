import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso

/-! # Weakly equivalent bases of genuine cuspidal segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uA uG uF uV u

section WeakTwists

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {G : Type uG} [Group G] [TopologicalSpace G] {r n : ℕ}
  {ι : A →* G} {p : G →* GeneralLinear r F} {hp : Continuous p}
  {hpι : ∀ a, p (ι a) = 1} {hn : (n : F) ≠ 0} {ε : FaithfulCoefficientCharacter A}
  {V W : GenuineSmoothRep.{uA, uG, uV} ι ε}

set_option maxHeartbeats 600000 in
/-- Weak equivalences commute with a simultaneous real-power twist. -/
theorem IsKPWeaklyEquivalent.realPowerTwist
    (h : IsKPWeaklyEquivalent ι p hp hpι n hn ε V W) (s : ℝ) :
    IsKPWeaklyEquivalent ι p hp hpι n hn ε
      ((kpRealPowerTwist ι p hp hpι ε s).obj V) ((kpRealPowerTwist ι p hp hpι ε s).obj W) := by
  obtain ⟨χ, hχ, ⟨e⟩⟩ := h
  let T := kpRealPowerTwist ι p hp hpι ε s
  let C := kpDeterminantTwist ι p hp hpι n hn ε χ hχ
  have hrep : (C.obj (T.obj V)).obj.representation = (T.obj (C.obj V)).obj.representation := by
    change Langlands.twist (kpDeterminantCharacter p χ)
        (Langlands.twist (kpRealPowerCharacter p s) V.obj.representation) =
      Langlands.twist (kpRealPowerCharacter p s)
        (Langlands.twist (kpDeterminantCharacter p χ) V.obj.representation)
    rw [Langlands.twist_twist, Langlands.twist_twist]
    congr 1
    ext g
    simp [mul_comm]
  let e₀ : C.obj (T.obj V) ≅ T.obj (C.obj V) :=
    ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hrep))
  exact ⟨χ, hχ, ⟨e₀ ≪≫ T.mapIso e⟩⟩

end WeakTwists

section Segments

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

set_option maxHeartbeats 1000000 in
/-- Replacing the base by a weakly equivalent representation preserves a reducibility exponent. -/
theorem IsKPReducibilityExponent.of_weakEquivalence {r : ℕ} {hr : 0 < r}
    {V W : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε} {s : ℝ}
    (h : IsKPReducibilityExponent hn hA K H c D ε hr V s)
    (hweak : letI := (D r).topology;
      IsKPWeaklyEquivalent (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
        (projection_inl (Cover r)) n hn ε V W) :
    IsKPReducibilityExponent hn hA K H c D ε hr W s := by
  let := (D r).topology
  let hrev := (isKPWeaklyEquivalent_equivalence (inl (Cover r)) (projection (Cover r))
    (D r).continuous_projection (projection_inl (Cover r)) n hn ε).symm hweak
  refine ⟨h.1, fun m t ω τ hτ => ?_⟩
  let B := Shahidi.twoBlocks r r hr hr
  let Rep := fun i => KPGenuineSmoothRep.{u, u} (Cover i) (D i).topology ε
  let Tw := kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
    (projection_inl (Cover r)) ε t
  let W₂ := twoBlocksFamily (T := Rep) hr hr W (Tw.obj W)
  let V₂ := twoBlocksFamily (T := Rep) hr hr V (Tw.obj V)
  have hfac (i : Fin 2) :
      letI := (D (B.size i)).topology;
      IsKPWeaklyEquivalent (inl (Cover (B.size i))) (projection (Cover (B.size i)))
        (D (B.size i)).continuous_projection (projection_inl (Cover (B.size i)))
        n hn ε (W₂ i) (V₂ i) := by
    fin_cases i
    · exact hrev
    · exact hrev.realPowerTwist t
  have hT := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences B n (Cover (r + r))
    hn (D (r + r)) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i))
    Nat.zero_lt_two hfac hτ
  exact h.2 m t ω τ hT

set_option maxHeartbeats 600000 in
/-- A tensor realization at a positive reducibility exponent detects that exponent uniquely. -/
theorem IsKPReducibilityExponent.eq_of_tensor_at_first {r : ℕ} {hr : 0 < r}
    {V : KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε} {s t : ℝ}
    (hs : IsKPReducibilityExponent hn hA K H c D ε hr V s)
    (ht : IsKPReducibilityExponent hn hA K H c D ε hr V t) :
    let B := Shahidi.twoBlocks r r hr hr
    let Rep := fun i => KPGenuineSmoothRep.{u, u} (Cover i) (D i).topology ε
    letI := (D r).topology
    let Tw := kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
      (projection_inl (Cover r)) ε s
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (Cover (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (ω : Subgroup.center (Cover (r + r)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (Cover (r + r)) (D (r + r)).topology ε B),
      IsGenuineMetaplecticTensorProduct B n (Cover (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := Rep) hr hr V (Tw.obj V)) ω τ → s = t := by
  intro B Rep Tw m ω τ hτ
  have hred := (hs.2 m s ω τ hτ).mpr (Or.inl rfl)
  rcases (ht.2 m s ω τ hτ).mp hred with heq | hneg
  · exact heq
  · have hs₀ := hs.1
    have ht₀ := ht.1
    linarith

set_option maxHeartbeats 1000000 in
/-- On a common interval and with the same exponent, a weak equivalence of the bases
transports both segment constituent predicates with the same ambient central character. -/
theorem KPCuspidalSegment.constituents_of_weakBase
    (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hr : Δ.val.rank = Γ.val.rank) (hl : Δ.val.length = Γ.val.length)
    (ha : Δ.val.start = Γ.val.start) (hs : Δ.val.exponent = Γ.val.exponent)
    (hweak : let r := Γ.val.rank;
      let Rep := fun i => KPGenuineSmoothRep.{u, u} (Cover i) (D i).topology ε;
      letI := (D r).topology;
      IsKPWeaklyEquivalent (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
        (projection_inl (Cover r)) n hn ε (Eq.ndrec (motive := Rep) Δ.val.base hr) Γ.val.base) :
    let Rep := fun r => KPGenuineSmoothRep.{u, u} (Cover r) (D r).topology ε
    let hd : Δ.val.degree = Γ.val.degree := congrArg₂ Nat.mul hl hr
    ∀ (ω : Subgroup.center (Cover Δ.val.degree).Extension →* ℂˣ) (X : Rep Δ.val.degree),
      let ω' := Eq.ndrec (motive := fun r => Subgroup.center (Cover r).Extension →* ℂˣ) ω hd
      let X' := Eq.ndrec (motive := Rep) X hd
      (IsKPSegmentSocle hn hA K H c D ε Δ.val ω X →
        IsKPSegmentSocle hn hA K H c D ε Γ.val ω' X') ∧
      (IsKPSegmentHead hn hA K H c D ε Δ.val ω X →
        IsKPSegmentHead hn hA K H c D ε Γ.val ω' X') := by
  obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩ := Δ
  obtain ⟨⟨r', hr₀', π, t, b, k', hk'⟩, hΓ⟩ := Γ
  change r = r' at hr
  change k = k' at hl
  change a = b at ha
  change s = t at hs
  subst r'
  subst k'
  subst b
  subst t
  intro Rep hd ω X ω' X'
  dsimp only [ω', X']
  let Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε := ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩
  let Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε := ⟨⟨r, hr₀', π, s, a, k, hk'⟩, hΓ⟩
  let B := Δ.val.shape
  have hfac (i : Fin B.length) :
      letI := (D (B.size i)).topology;
      IsKPWeaklyEquivalent (inl (Cover (B.size i))) (projection (Cover (B.size i)))
        (D (B.size i)).continuous_projection (projection_inl (Cover (B.size i)))
        n hn ε (Δ.val.factors i) (Γ.val.factors i) := by
    have hb : letI := (D r).topology;
        IsKPWeaklyEquivalent (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
          (projection_inl (Cover r)) n hn ε ρ π := hweak
    let := (D r).topology
    exact hb.realPowerTwist (s * ((a : ℝ) + (i.val : ℝ)))
  constructor <;> intro h <;> obtain ⟨m, τ, hτ, hX⟩ := h
  all_goals
    refine ⟨m, τ, ?_, hX⟩
    exact IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences B n (Cover Δ.val.degree)
      hn (D Δ.val.degree) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) Δ.val.length_pos hfac hτ

end Segments

end Langlands.KazhdanPatterson
