import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.Covering.KazhdanPatterson.KPCoverLiftUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationStatement

/-! # Recovering the character at star elements from the linear lift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Formula

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The factor on the left of the lifting identity is positive on the regular locus. -/
theorem kpWeylDiscriminantFactor_pos {g : GeneralLinear r F} (hg : IsRegularSemisimple g) :
    0 < kpWeylDiscriminantFactor g := by
  have hd := BaseChange.det_ordinaryWeylDifferential g hg
  exact Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
    (hd.2 ▸ hd.1.ne_zero))

/-- The right side of Zou (3.2) divided by the Weyl factor at `x ^ n`. Its character
interpretation concerns `x` with regular semisimple `x ^ n`. -/
def kpStarCharacterTransform (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (b : GeneralLinear r F → ℂ) (x : GeneralLinear r F) : ℂ :=
  (((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) *
    ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * b t *
        (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) / (kpWeylDiscriminantFactor (x ^ n) : ℂ)

/-- Any choice of the linear character values on the power fibre gives the same
character value on the cover at the star element. -/
theorem IsKPCharacterLift.hasCharacterValue_star {hn : (n : F) ≠ 0}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ (hρ : IsAdmissible ρ) (hπ : IsAdmissible π) (x : GeneralLinear r F),
      IsRegularSemisimple (x ^ n) → ∀ b : GeneralLinear r F → ℂ,
      (∀ t, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) →
      HasCharacterValue ρ hρ (kpTwistedStarMap hn K H c x)
        (kpStarCharacterTransform hn K H c ε b x) := by
  intro hρ hπ x hx b hb
  obtain ⟨_, _, hrel⟩ := h.2.2.2
  obtain ⟨a, b', ha, hb', heq⟩ := hrel x hx
  have hd := Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx).ne'
  suffices kpStarCharacterTransform hn K H c ε b x = a by rwa [this]
  unfold kpStarCharacterTransform
  rw [div_eq_iff hd, mul_comm a, heq]
  congr 1
  apply finsum_congr
  intro t
  apply finsum_congr
  intro ht
  have _ := LocalFieldTopology.t2Space F
  have _ := LocalFieldTopology.generalLinear_t2Space F r
  have _ := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  rw [(hb t ht).unique (hb' t ht)]

end Formula

/-- At fixed central character, star character determination implies uniqueness on
the covering side of the lifting relation (Zou, Remark 3.2). -/
theorem kpCoverLiftUniqueness_of_starCharacterDetermination
    (hstar : KPStarCharacterDeterminationStatement) : KPCoverLiftUniquenessStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ωt L L' W _ _ π hω hω' h h'
  obtain ⟨hL, hπ, hrel⟩ := h.2.2.2
  obtain ⟨hL', _, _⟩ := h'.2.2.2
  refine hstar F n hζ hn hA H hH r hr c hc ψ hψ D ε ωt L L' h.1 h'.1 hω hω' hL hL' ?_
  intro x hx
  obtain ⟨_, b, _, hb, _⟩ := hrel x hx
  exact ⟨_, h.hasCharacterValue_star hL hπ x hx b hb, h'.hasCharacterValue_star hL' hπ x hx b hb⟩

end Langlands.KazhdanPatterson
