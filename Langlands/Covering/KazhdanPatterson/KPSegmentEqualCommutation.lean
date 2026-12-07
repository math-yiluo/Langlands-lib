import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedInduction

/-! # Weakly equal segments

The first case in the proof of Lemma A.7 of Lapid and Mínguez (two equal segments
`Δ₁ = Δ₂ = [a, b]_ρ`), in the form needed by Kaplan, Lapid and Zou for Proposition 7.4: here the
two segments are only weakly equal (their lines agree up to a shift, with equal starts and
lengths). With `b(Δᵢ)` the first member and `⁻Δᵢ` the rest of `Δᵢ`, the product
`Z(Δ₁) × Z(Δ₂)` embeds in `(b(Δ₁) × b(Δ₂)) × (Z(⁻Δ₁) × Z(⁻Δ₂))` and is a quotient of
`(Z(⁻Δ₁) × Z(⁻Δ₂)) × (b(Δ₁) × b(Δ₂))`; the two inner products are irreducible by the induction
hypothesis, and their weak cuspidal supports are disjoint. Corollary 5.5 of Kaplan, Lapid and Zou
(the analogue of Lemma A.8 of Lapid and Mínguez) then gives irreducibility.

`KPProductCalculus.isIrreducible_of_doublePeel` is the representation-theoretic step for
arbitrary irreducible factors; `KPProductCalculus.segmentsCommute_of_equal` applies it to weakly
equal segments; `kpSegmentsCommute_of_equal` is the case for the Kazhdan–Patterson covers, and
`kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase` removes the equal-segments hypothesis
from `kpSegmentsCommute_of_not_isWeaklyLinked_of_base`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

private theorem isSubrepresentation_trans' {G : Type*} [Group G] [TopologicalSpace G]
    {A B C : SmoothRep.{0, _, _} ℂ G} (h₁ : SmoothRep.IsSubrepresentation A B)
    (h₂ : SmoothRep.IsSubrepresentation B C) : SmoothRep.IsSubrepresentation A C := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f ≫ g, fun u v huv => hf (hg huv)⟩

private theorem isQuotient_trans' {G : Type*} [Group G] [TopologicalSpace G]
    {A B C : SmoothRep.{0, _, _} ℂ G} (h₁ : SmoothRep.IsQuotient A B)
    (h₂ : SmoothRep.IsQuotient B C) : SmoothRep.IsQuotient A C := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨g ≫ f, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := hf a
  obtain ⟨x, rfl⟩ := hg b
  exact ⟨x, rfl⟩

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

set_option maxHeartbeats 1600000 in
/-- The irreducibility step of the equal-segments case of Lemma A.7 of Lapid and Mínguez. Let
`ρ₁, Y₁, π₁, ρ₂, Y₂, π₂` be irreducible of ranks `p₁, q₁, s₁, p₂, q₂, s₂`. For `i = 1, 2` let `πᵢ`
be a subrepresentation of a product `ρᵢ × Yᵢ` and a quotient of a product `Yᵢ × ρᵢ` (at any
central characters). Let `Y`, `V`, `W₁`, `W₂` be irreducible products, each in both orders at
one central character, of `(π₁, ρ₂)`, `(π₁, Y₂)`, `(ρ₁, ρ₂)` and `(Y₁, Y₂)`. Let `P₁₂` be a product
of `(π₁, π₂)` at `ω`, and suppose that the metaplectic tensor products of `(W₁, W₂)` for `ω` occur
with multiplicity one in the Jacquet modules of their inductions. Then `P₁₂` is irreducible.

`P₁₂` is a subrepresentation of `W₁ × W₂` and a quotient of `W₂ × W₁`, at `ω`: by induction in
stages, `π₁ × π₂ ⊆ π₁ × ρ₂ × Y₂ ≅ Y × Y₂ ≅ ρ₂ × π₁ × Y₂ ≅ ρ₂ × V`, `V ⊆ ρ₁ × Y₁ × Y₂ ≅ ρ₁ × W₂`, so
`ρ₂ × V ⊆ ρ₂ × ρ₁ × W₂ ≅ W₁ × W₂`; and `π₁ × Y₂ × ρ₂ ↠ π₁ × π₂`, `π₁ × Y₂ × ρ₂ ≅ V × ρ₂`,
`Y₂ × Y₁ × ρ₁ ↠ V` with `Y₂ × Y₁ × ρ₁ ≅ W₂ × ρ₁`, so `W₂ × ρ₁ × ρ₂ ↠ V × ρ₂` and
`W₂ × ρ₁ × ρ₂ ≅ W₂ × W₁`. Corollary 5.5 of Kaplan, Lapid and Zou concludes. -/
theorem KPProductCalculus.isIrreducible_of_doublePeel (hcalc : KPProductCalculus hn hA K H c D ε)
    {p₁ q₁ s₁ p₂ q₂ s₂ N sY sV sW₁ sW₂ : ℕ} (hp₁ : 0 < p₁) (hq₁ : 0 < q₁) (hp₂ : 0 < p₂)
    (hq₂ : 0 < q₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : p₁ + q₁ = s₁) (h₁' : q₁ + p₁ = s₁) (h₂ : p₂ + q₂ = s₂) (h₂' : q₂ + p₂ = s₂)
    (hN : s₁ + s₂ = N) (hY : s₁ + p₂ = sY) (hY' : p₂ + s₁ = sY) (hV : s₁ + q₂ = sV)
    (hV' : q₂ + s₁ = sV) (hW₁ : p₁ + p₂ = sW₁) (hW₁' : p₂ + p₁ = sW₁) (hW₂ : q₁ + q₂ = sW₂)
    (hW₂' : q₂ + q₁ = sW₂) (hW : sW₁ + sW₂ = N) (hW' : sW₂ + sW₁ = N)
    {ρ₁ : 𝓡 p₁} {Y₁ : 𝓡 q₁} {π₁ I₁ I₁' : 𝓡 s₁} {ρ₂ : 𝓡 p₂} {Y₂ : 𝓡 q₂} {π₂ I₂ I₂' : 𝓡 s₂}
    {Y : 𝓡 sY} {V : 𝓡 sV} {W₁ : 𝓡 sW₁} {W₂ : 𝓡 sW₂}
    (hρ₁ : letI := (D p₁).topology; ρ₁.obj.IsIrreducible)
    (hY₁ : letI := (D q₁).topology; Y₁.obj.IsIrreducible)
    (hπ₁ : letI := (D s₁).topology; π₁.obj.IsIrreducible)
    (hρ₂ : letI := (D p₂).topology; ρ₂.obj.IsIrreducible)
    (hY₂ : letI := (D q₂).topology; Y₂.obj.IsIrreducible)
    (hπ₂ : letI := (D s₂).topology; π₂.obj.IsIrreducible)
    {ω₁ ω₁' : Subgroup.center (𝒢 s₁).Extension →* ℂˣ}
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p₁ q₁ hp₁ hq₁ h₁)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hp₁ hq₁ h₁ ρ₁ Y₁) ω₁ I₁)
    (hsub₁ : letI := (D s₁).topology; π₁.obj.IsSubrepresentation I₁.obj)
    (hI₁' : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q₁ p₁ hq₁ hp₁ h₁')
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hq₁ hp₁ h₁' Y₁ ρ₁) ω₁' I₁')
    (hquot₁ : letI := (D s₁).topology; π₁.obj.IsQuotient I₁'.obj)
    {ω₂ ω₂' : Subgroup.center (𝒢 s₂).Extension →* ℂˣ}
    (hI₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p₂ q₂ hp₂ hq₂ h₂)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hp₂ hq₂ h₂ ρ₂ Y₂) ω₂ I₂)
    (hsub₂ : letI := (D s₂).topology; π₂.obj.IsSubrepresentation I₂.obj)
    (hI₂' : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q₂ p₂ hq₂ hp₂ h₂')
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hq₂ hp₂ h₂' Y₂ ρ₂) ω₂' I₂')
    (hquot₂ : letI := (D s₂).topology; π₂.obj.IsQuotient I₂'.obj)
    {ωY : Subgroup.center (𝒢 sY).Extension →* ℂˣ}
    (hYc : IsKPCommutingProduct hn hA K H c D ε hs₁ hp₂ hY hY' π₁ ρ₂ ωY Y)
    {ωV : Subgroup.center (𝒢 sV).Extension →* ℂˣ}
    (hVc : IsKPCommutingProduct hn hA K H c D ε hs₁ hq₂ hV hV' π₁ Y₂ ωV V)
    {ωW₁ : Subgroup.center (𝒢 sW₁).Extension →* ℂˣ}
    (hW₁c : IsKPCommutingProduct hn hA K H c D ε hp₁ hp₂ hW₁ hW₁' ρ₁ ρ₂ ωW₁ W₁)
    {ωW₂ : Subgroup.center (𝒢 sW₂).Extension →* ℂˣ}
    (hW₂c : IsKPCommutingProduct hn hA K H c D ε hq₁ hq₂ hW₂ hW₂' Y₁ Y₂ ωW₂ W₂)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofPair sW₁ sW₂ (by omega) (by omega) hW) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) (by omega) (by omega) hW W₁ W₂) ω)
    {P₁₂ : 𝓡 N}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair s₁ s₂ hs₁ hs₂ hN)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hs₁ hs₂ hN π₁ π₂) ω P₁₂) :
    letI := (D N).topology; P₁₂.obj.IsIrreducible := by
  obtain ⟨hYirr, hY₁p, hY₂p⟩ := hYc
  obtain ⟨hVirr, hV₁p, hV₂p⟩ := hVc
  obtain ⟨hW₁irr, hW₁₁, hW₁₂⟩ := hW₁c
  obtain ⟨hW₂irr, hW₂₁, hW₂₂⟩ := hW₂c
  have hsY : 0 < sY := by omega
  have hsV : 0 < sV := by omega
  have hsW₁ : 0 < sW₁ := by omega
  have hsW₂ : 0 < sW₂ := by omega
  have hN0 : 0 < N := by omega
  -- one-block self products
  obtain ⟨_, hρ₁s⟩ := hcalc.exists_oneBlock_self hp₁ hρ₁
  obtain ⟨_, hρ₂s⟩ := hcalc.exists_oneBlock_self hp₂ hρ₂
  obtain ⟨_, hY₂s⟩ := hcalc.exists_oneBlock_self hq₂ hY₂
  obtain ⟨_, hπ₁s⟩ := hcalc.exists_oneBlock_self hs₁ hπ₁
  obtain ⟨_, hW₂s⟩ := hcalc.exists_oneBlock_self hsW₂ hW₂irr
  -- scalar values
  obtain ⟨hgen, hω⟩ := hcalc.pair_scalar hs₁ hs₂ hN hπ₁ hπ₂ hP₁₂
  obtain ⟨hgenV, hωV⟩ := hcalc.pair_scalar hs₁ hq₂ hV hπ₁ hY₂ hV₁p
  have hπ₁v : ∀ z, kpScalarPowerValue π₁ z = kpScalarPowerValue ρ₁ z * kpScalarPowerValue Y₁ z :=
    fun z => (hI₁.kpScalarPowerValue_of_isSubrepresentation hπ₁ hsub₁ z).trans
      ((hcalc.pair_scalar hp₁ hq₁ h₁ hρ₁ hY₁ hI₁).2 z)
  have hπ₂v : ∀ z, kpScalarPowerValue π₂ z = kpScalarPowerValue ρ₂ z * kpScalarPowerValue Y₂ z :=
    fun z => (hI₂.kpScalarPowerValue_of_isSubrepresentation hπ₂ hsub₂ z).trans
      ((hcalc.pair_scalar hp₂ hq₂ h₂ hρ₂ hY₂ hI₂).2 z)
  have hYv : ∀ z, kpScalarPowerValue Y z = kpScalarPowerValue π₁ z * kpScalarPowerValue ρ₂ z :=
    fun z => (hY₁p.kpScalarPowerValue_of_isSubrepresentation hYirr
      (SmoothRep.isSubrepresentation_self _) z).trans
      ((hcalc.pair_scalar hs₁ hp₂ hY hπ₁ hρ₂ hY₁p).2 z)
  have hVv : ∀ z, kpScalarPowerValue V z = kpScalarPowerValue π₁ z * kpScalarPowerValue Y₂ z :=
    fun z => (hV₁p.kpScalarPowerValue_of_isSubrepresentation hVirr
      (SmoothRep.isSubrepresentation_self _) z).trans
      ((hcalc.pair_scalar hs₁ hq₂ hV hπ₁ hY₂ hV₁p).2 z)
  have hW₁v : ∀ z, kpScalarPowerValue W₁ z = kpScalarPowerValue ρ₁ z * kpScalarPowerValue ρ₂ z :=
    fun z => (hW₁₁.kpScalarPowerValue_of_isSubrepresentation hW₁irr
      (SmoothRep.isSubrepresentation_self _) z).trans
      ((hcalc.pair_scalar hp₁ hp₂ hW₁ hρ₁ hρ₂ hW₁₁).2 z)
  have hW₂v : ∀ z, kpScalarPowerValue W₂ z = kpScalarPowerValue Y₁ z * kpScalarPowerValue Y₂ z :=
    fun z => (hW₂₁.kpScalarPowerValue_of_isSubrepresentation hW₂irr
      (SmoothRep.isSubrepresentation_self _) z).trans
      ((hcalc.pair_scalar hq₁ hq₂ hW₂ hY₁ hY₂ hW₂₁).2 z)
  -- the products at `ω`
  obtain ⟨T₁, hT₁⟩ := hcalc.exists_triple hs₁ hp₂ hq₂ (by omega) hπ₁ hρ₂ hY₂ hgen
    fun z => by rw [hω, hπ₂v]; ring
  obtain ⟨S₁, hS₁⟩ := hcalc.exists_pair hsY hq₂ (by omega : sY + q₂ = N) hYirr hY₂ hgen
    fun z => by rw [hω, hπ₂v, hYv]; ring
  obtain ⟨T₂, hT₂⟩ := hcalc.exists_triple hp₂ hs₁ hq₂ (by omega) hρ₂ hπ₁ hY₂ hgen
    fun z => by rw [hω, hπ₂v]; ring
  obtain ⟨S₂, hS₂⟩ := hcalc.exists_pair hp₂ hsV (by omega : p₂ + sV = N) hρ₂ hVirr hgen
    fun z => by rw [hω, hπ₂v, hVv]; ring
  obtain ⟨T₄, hT₄⟩ := hcalc.exists_triple hp₂ hp₁ hsW₂ (by omega) hρ₂ hρ₁ hW₂irr hgen
    fun z => by rw [hω, hπ₂v, hπ₁v, hW₂v]; ring
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair hsW₁ hsW₂ hW hW₁irr hW₂irr hgen
    fun z => by rw [hω, hπ₂v, hπ₁v, hW₁v, hW₂v]; ring
  obtain ⟨T₅, hT₅⟩ := hcalc.exists_triple hs₁ hq₂ hp₂ (by omega) hπ₁ hY₂ hρ₂ hgen
    fun z => by rw [hω, hπ₂v]; ring
  obtain ⟨S₃, hS₃⟩ := hcalc.exists_pair hsV hp₂ (by omega : sV + p₂ = N) hVirr hρ₂ hgen
    fun z => by rw [hω, hπ₂v, hVv]; ring
  obtain ⟨T₇, hT₇⟩ := hcalc.exists_triple hsW₂ hp₁ hp₂ (by omega) hW₂irr hρ₁ hρ₂ hgen
    fun z => by rw [hω, hπ₂v, hπ₁v, hW₂v]; ring
  obtain ⟨Q', hQ'⟩ := hcalc.exists_pair hsW₂ hsW₁ hW' hW₂irr hW₁irr hgen
    fun z => by rw [hω, hπ₂v, hπ₁v, hW₁v, hW₂v]; ring
  -- the products at `ωV`
  obtain ⟨T₃, hT₃⟩ := hcalc.exists_triple hp₁ hq₁ hq₂ (by omega) hρ₁ hY₁ hY₂ hgenV
    fun z => by rw [hωV, hπ₁v]
  obtain ⟨R, hR⟩ := hcalc.exists_pair hp₁ hsW₂ (by omega : p₁ + sW₂ = sV) hρ₁ hW₂irr hgenV
    fun z => by rw [hωV, hπ₁v, hW₂v]; ring
  obtain ⟨T₆, hT₆⟩ := hcalc.exists_triple hq₂ hq₁ hp₁ (by omega) hY₂ hY₁ hρ₁ hgenV
    fun z => by rw [hωV, hπ₁v]; ring
  obtain ⟨R', hR'⟩ := hcalc.exists_pair hsW₂ hp₁ (by omega : sW₂ + p₁ = sV) hW₂irr hρ₁ hgenV
    fun z => by rw [hωV, hπ₁v, hW₂v]; ring
  -- induction in stages: the embedding
  have c₂ := (hcalc.assoc.rightTriple hs₁ hp₂ hq₂ h₂ hN hπ₁ hρ₂ hY₂ hπ₂ hπ₁s hI₂ hP₁₂ hT₁).1
    hsub₂
  obtain ⟨e₃⟩ := (hcalc.assoc.leftTriple hs₁ hp₂ hq₂ hY (by omega) hπ₁ hρ₂ hY₂ hYirr hY₁p hY₂s
    hS₁ hT₁).2.2 ⟨Iso.refl Y⟩
  obtain ⟨e₃'⟩ := (hcalc.assoc.leftTriple hp₂ hs₁ hq₂ hY' (by omega) hρ₂ hπ₁ hY₂ hYirr hY₂p hY₂s
    hS₁ hT₂).2.2 ⟨Iso.refl Y⟩
  obtain ⟨e₄⟩ := (hcalc.assoc.rightTriple hp₂ hs₁ hq₂ hV (by omega) hρ₂ hπ₁ hY₂ hVirr hρ₂s hV₁p
    hS₂ hT₂).2.2 ⟨Iso.refl V⟩
  have c₅ := (hcalc.assoc.leftTriple hp₁ hq₁ hq₂ h₁ hV hρ₁ hY₁ hY₂ hπ₁ hI₁ hY₂s hV₁p hT₃).1
    hsub₁
  obtain ⟨e₆⟩ := (hcalc.assoc.rightTriple hp₁ hq₁ hq₂ hW₂ (by omega) hρ₁ hY₁ hY₂ hW₂irr hρ₁s
    hW₂₁ hR hT₃).2.2 ⟨Iso.refl W₂⟩
  have hVR : letI := (D sV).topology; V.obj.IsSubrepresentation R.obj := by
    let := (D sV).topology
    exact c₅.trans_iso ((ObjectProperty.ι _).mapIso e₆.symm)
  have c₇ := (hcalc.assoc.rightTriple hp₂ hp₁ hsW₂ (by omega : p₁ + sW₂ = sV)
    (by omega : p₂ + sV = N) hρ₂ hρ₁ hW₂irr hVirr hρ₂s hR hS₂ hT₄).1 hVR
  obtain ⟨e₈⟩ := (hcalc.assoc.leftTriple hp₂ hp₁ hsW₂ hW₁' hW hρ₂ hρ₁ hW₂irr hW₁irr hW₁₂ hW₂s
    hQ hT₄).2.2 ⟨Iso.refl W₁⟩
  -- induction in stages: the quotient
  have q₁c := (hcalc.assoc.rightTriple hs₁ hq₂ hp₂ h₂' hN hπ₁ hY₂ hρ₂ hπ₂ hπ₁s hI₂' hP₁₂
    hT₅).2.1 hquot₂
  obtain ⟨f₂⟩ := (hcalc.assoc.leftTriple hs₁ hq₂ hp₂ hV (by omega) hπ₁ hY₂ hρ₂ hVirr hV₁p hρ₂s
    hS₃ hT₅).2.2 ⟨Iso.refl V⟩
  have q₃c := (hcalc.assoc.rightTriple hq₂ hq₁ hp₁ h₁' hV' hY₂ hY₁ hρ₁ hπ₁ hY₂s hI₁' hV₂p
    hT₆).2.1 hquot₁
  obtain ⟨f₄⟩ := (hcalc.assoc.leftTriple hq₂ hq₁ hp₁ hW₂' (by omega) hY₂ hY₁ hρ₁ hW₂irr hW₂₂
    hρ₁s hR' hT₆).2.2 ⟨Iso.refl W₂⟩
  have hVR' : letI := (D sV).topology; V.obj.IsQuotient R'.obj := by
    let := (D sV).topology
    exact q₃c.trans_iso ((ObjectProperty.ι _).mapIso f₄.symm)
  have q₅c := (hcalc.assoc.leftTriple hsW₂ hp₁ hp₂ (by omega : sW₂ + p₁ = sV)
    (by omega : sV + p₂ = N) hW₂irr hρ₁ hρ₂ hVirr hR' hρ₂s hS₃ hT₇).2.1 hVR'
  obtain ⟨f₆⟩ := (hcalc.assoc.rightTriple hsW₂ hp₁ hp₂ hW₁ hW' hW₂irr hρ₁ hρ₂ hW₁irr hW₂s hW₁₁
    hQ' hT₇).2.2 ⟨Iso.refl W₁⟩
  let := (D N).topology
  have hsub : P₁₂.obj.IsSubrepresentation Q.obj :=
    isSubrepresentation_trans'
      (c₂.trans_iso ((ObjectProperty.ι _).mapIso (e₃.symm ≪≫ e₃' ≪≫ e₄.symm)))
      (c₇.trans_iso ((ObjectProperty.ι _).mapIso e₈.symm))
  have hquot : P₁₂.obj.IsQuotient Q'.obj :=
    isQuotient_trans' (q₁c.trans_iso ((ObjectProperty.ι _).mapIso f₂.symm))
      (q₅c.trans_iso ((ObjectProperty.ι _).mapIso f₆.symm))
  exact hcalc.criterion.pair hsW₁ hsW₂ hW hW' hW₁irr hW₂irr hQ hQ' hmult
    (hP₁₂.nontrivial hN0) hP₁₂.hasFiniteLength hsub hquot

omit [NeZero n] in
/-- The member of the one-member initial subsegment `[a, a]_ρ` of `Δ = [a, b]_ρ` has the weak
class of `ρν_ρ^a`. -/
theorem KPCuspidalSegment.memberWeakClass_initial_one
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (l : ℕ) (hl : l < 1) :
    (Δ.initial 1 Nat.one_pos).memberWeakClass l = Δ.weakClassAt Δ.val.start := by
  obtain rfl : l = 0 := by omega
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, KPCuspidalSegment.weakClassAt_initial]
  congr 1
  show Δ.val.start + ((0 : ℕ) : ℤ) = Δ.val.start
  simp

omit [NeZero n] in
/-- The member at offset `l` of the terminal subsegment `[a + 1, b]_ρ` of `Δ = [a, b]_ρ` has the
weak class of `ρν_ρ^{a + 1 + l}`. -/
theorem KPCuspidalSegment.memberWeakClass_terminal_one
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ.val.length) (l : ℕ) :
    (Δ.terminal 1 hlen).memberWeakClass l = Δ.weakClassAt (Δ.val.start + 1 + l) := by
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, KPCuspidalSegment.weakClassAt_terminal]
  rfl

/-- The equal-segments case of Lemma A.7 of Lapid and Mínguez, for weakly equal segments: let
`Δ₂` and `Δ₁` have the same rank, at least two members and equal lengths, and let the line of
`Δ₂` be the line of `Δ₁` shifted by `k` with `c + k = a` for the starts `c` of `Δ₂` and `a` of
`Δ₁`. If weakly nested pairs of total length less than `m` commute and
`Δ₁.val.length + Δ₂.val.length ≤ m`, then `Z(Δ₁)` and `Z(Δ₂)` commute. -/
theorem KPProductCalculus.segmentsCommute_of_equal (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε) {m : ℕ}
    (ih : KPNestedCommuteBelow hn hA K H c D ε m)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (k : ℤ)
    (hm : Δ₁.val.length + Δ₂.val.length ≤ m) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (hs : Δ₂.val.start + k = Δ₁.val.start) (hl : Δ₂.val.length = Δ₁.val.length)
    (h2 : 2 ≤ Δ₂.val.length) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  have hlen₁ : 1 < Δ₁.val.length := by omega
  have hlen₂ : 1 < Δ₂.val.length := by omega
  have hI₁s : (Δ₁.initial 1 Nat.one_pos).val.start = Δ₁.val.start := rfl
  have hI₁l : (Δ₁.initial 1 Nat.one_pos).val.length = 1 := rfl
  have hI₂s : (Δ₂.initial 1 Nat.one_pos).val.start = Δ₂.val.start := rfl
  have hI₂l : (Δ₂.initial 1 Nat.one_pos).val.length = 1 := rfl
  have hT₁s : (Δ₁.terminal 1 hlen₁).val.start = Δ₁.val.start + 1 := rfl
  have hT₁l : (Δ₁.terminal 1 hlen₁).val.length = Δ₁.val.length - 1 := rfl
  have hT₂s : (Δ₂.terminal 1 hlen₂).val.start = Δ₂.val.start + 1 := rfl
  have hT₂l : (Δ₂.terminal 1 hlen₂).val.length = Δ₂.val.length - 1 := rfl
  -- the four commutations from the induction hypothesis
  have C₁ : KPSegmentsCommute hn hA K H c D ε (Δ₁.initial 1 Nat.one_pos)
      (Δ₂.initial 1 Nat.one_pos) := by
    have hlt : (Δ₁.initial 1 Nat.one_pos).val.length +
        (Δ₂.initial 1 Nat.one_pos).val.length < m := by
      rw [hI₁l, hI₂l]
      omega
    exact ih _ _ hlt hrank ⟨k, fun y => hk y, by omega, by omega⟩
  have C₂ : KPSegmentsCommute hn hA K H c D ε (Δ₁.terminal 1 hlen₁) (Δ₂.terminal 1 hlen₂) := by
    have hlt : (Δ₁.terminal 1 hlen₁).val.length + (Δ₂.terminal 1 hlen₂).val.length < m := by
      rw [hT₁l, hT₂l]
      omega
    exact ih _ _ hlt hrank ⟨k, fun y => hk y, by omega, by omega⟩
  have C₃ : KPSegmentsCommute hn hA K H c D ε Δ₁ (Δ₂.initial 1 Nat.one_pos) := by
    have hlt : Δ₁.val.length + (Δ₂.initial 1 Nat.one_pos).val.length < m := by
      rw [hI₂l]
      omega
    exact ih _ _ hlt hrank ⟨k, fun y => hk y, by omega, by omega⟩
  have C₄ : KPSegmentsCommute hn hA K H c D ε Δ₁ (Δ₂.terminal 1 hlen₂) := by
    have hlt : Δ₁.val.length + (Δ₂.terminal 1 hlen₂).val.length < m := by
      rw [hT₂l]
      omega
    exact ih _ _ hlt hrank ⟨k, fun y => hk y, by omega, by omega⟩
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N h h' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain ⟨_, b₁, hb₁⟩ := hex (Δ₁.initial 1 Nat.one_pos)
  obtain ⟨_, Z₁', hZ₁'⟩ := hex (Δ₁.terminal 1 hlen₁)
  obtain ⟨_, b₂, hb₂⟩ := hex (Δ₂.initial 1 Nat.one_pos)
  obtain ⟨_, Z₂', hZ₂'⟩ := hex (Δ₂.terminal 1 hlen₂)
  have hd₁ : (Δ₁.val.initial 1 Nat.one_pos).degree + (Δ₁.val.terminal 1 hlen₁).degree =
      Δ₁.val.degree := Δ₁.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen₁
  have hd₂ : (Δ₂.val.initial 1 Nat.one_pos).degree + (Δ₂.val.terminal 1 hlen₂).degree =
      Δ₂.val.degree := Δ₂.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen₂
  have e₁ : (Δ₁.initial 1 Nat.one_pos).val.degree = (Δ₁.val.initial 1 Nat.one_pos).degree := rfl
  have e₂ : (Δ₂.initial 1 Nat.one_pos).val.degree = (Δ₂.val.initial 1 Nat.one_pos).degree := rfl
  have e₃ : (Δ₁.terminal 1 hlen₁).val.degree = (Δ₁.val.terminal 1 hlen₁).degree := rfl
  have e₄ : (Δ₂.terminal 1 hlen₂).val.degree = (Δ₂.val.terminal 1 hlen₂).degree := rfl
  have p₁ := (Δ₁.val.initial 1 Nat.one_pos).degree_pos
  have p₂ := (Δ₂.val.initial 1 Nat.one_pos).degree_pos
  have p₃ := (Δ₁.val.terminal 1 hlen₁).degree_pos
  have p₄ := (Δ₂.val.terminal 1 hlen₂).degree_pos
  have hI₁ := hcalc.exists_initialSplit_product Δ₁.val Δ₁.property.1.1 Δ₁.property.1.2 1
    Nat.one_pos hlen₁ hZ₁ hb₁ hZ₁'
  have hI₁' := hcalc.exists_terminalSplit_product_of_socle hrev Δ₁.val Δ₁.property.1.1
    Δ₁.property.1.2 Δ₁.property.2 1 Nat.one_pos hlen₁ hZ₁ hb₁ hZ₁'
  have hI₂ := hcalc.exists_initialSplit_product Δ₂.val Δ₂.property.1.1 Δ₂.property.1.2 1
    Nat.one_pos hlen₂ hZ₂ hb₂ hZ₂'
  have hI₂' := hcalc.exists_terminalSplit_product_of_socle hrev Δ₂.val Δ₂.property.1.1
    Δ₂.property.1.2 Δ₂.property.2 1 Nat.one_pos hlen₂ hZ₂ hb₂ hZ₂'
  obtain ⟨_, Y, hYc⟩ := hcalc.exists_isKPCommutingProduct C₃ hZ₁ hb₂ rfl (Nat.add_comm _ _)
  obtain ⟨_, V, hVc⟩ := hcalc.exists_isKPCommutingProduct C₄ hZ₁ hZ₂' rfl (Nat.add_comm _ _)
  obtain ⟨_, W₁, hW₁c⟩ := hcalc.exists_isKPCommutingProduct C₁ hb₁ hb₂ rfl (Nat.add_comm _ _)
  obtain ⟨_, W₂, hW₂c⟩ := hcalc.exists_isKPCommutingProduct C₂ hZ₁' hZ₂' rfl (Nat.add_comm _ _)
  -- the weak cuspidal supports of `W₁` and `W₂`
  have hW₁s := hcalc.kpWeakSupportInSegmentMembers hfac (Δ₁.initial 1 Nat.one_pos)
    (Δ₂.initial 1 Nat.one_pos) hrank rfl hb₁ hb₂ hW₁c.2.1 hW₁c.1
  have hW₂s := hcalc.kpWeakSupportInSegmentMembers hfac (Δ₁.terminal 1 hlen₁)
    (Δ₂.terminal 1 hlen₂) hrank rfl hZ₁' hZ₂' hW₂c.2.1 hW₂c.1
  have hρx : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε W₁ S →
      ∀ y ∈ S, y = Δ₁.weakClassAt Δ₁.val.start := by
    intro S hS y hy
    rcases hW₁s S hS y hy with ⟨l, hl⟩ | ⟨l, hl⟩
    · rw [← hl]
      exact Δ₁.memberWeakClass_initial_one l l.isLt
    · rw [← hl]
      exact (Δ₂.memberWeakClass_initial_one l l.isLt).trans ((hk _).trans (by rw [hs]))
  have hX : KPAvoidsWeakClass hn hA K H c D ε W₂ (Δ₁.weakClassAt Δ₁.val.start) := by
    refine hW₂s.kpAvoidsWeakClass (fun l hl' => ?_) (fun l hl' => ?_)
    · rw [Δ₁.memberWeakClass_terminal_one hlen₁] at hl'
      have := Δ₁.weakClassAt_injective hl'
      omega
    · rw [Δ₂.memberWeakClass_terminal_one hlen₂, hk] at hl'
      have := Δ₁.weakClassAt_injective hl'
      omega
  have hmult := hcrit.isKPProductJacquetMultiplicityOne_of_concentrated
    (by omega) (by omega) (by omega) hW₁c.1 hρx hW₂c.1 hX ω
  have hirr₁₂ := hcalc.isIrreducible_of_doublePeel
    (Δ₁.val.initial 1 Nat.one_pos).degree_pos (Δ₁.val.terminal 1 hlen₁).degree_pos
    (Δ₂.val.initial 1 Nat.one_pos).degree_pos (Δ₂.val.terminal 1 hlen₂).degree_pos
    Δ₁.val.degree_pos Δ₂.val.degree_pos hd₁ ((Nat.add_comm _ _).trans hd₁) hd₂
    ((Nat.add_comm _ _).trans hd₂) h rfl (Nat.add_comm _ _) rfl (Nat.add_comm _ _) rfl
    (Nat.add_comm _ _) rfl (Nat.add_comm _ _) (by omega) (by omega)
    hb₁.isIrreducible hZ₁'.isIrreducible hZ₁.isIrreducible hb₂.isIrreducible
    hZ₂'.isIrreducible hZ₂.isIrreducible hI₁.choose_spec.1 hI₁.choose_spec.2
    hI₁'.choose_spec.1 hI₁'.choose_spec.2 hI₂.choose_spec.1 hI₂.choose_spec.2
    hI₂'.choose_spec.1 hI₂'.choose_spec.2 hYc hVc hW₁c hW₂c hmult hP₁₂
  have e := hcomm.pair _ _ h h' hZ₁.isIrreducible hZ₂.isIrreducible hP₁₂ hP₂₁ hirr₁₂
  exact ⟨hirr₁₂, kpGenuine_isIrreducible_of_iso e.some hirr₁₂, e⟩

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

include hH hψ in
/-- For the Kazhdan–Patterson covers, the equal-segments case: for every faithful character `ε`
and every `m`, if weakly nested pairs of the same rank and total length less than `m` commute,
then weakly equal segments `Δ₁`, `Δ₂` of the same rank with at least two members and total length
at most `m` commute. This is the hypothesis `hequal` of `kpNestedCommuteBelow`. -/
theorem kpSegmentsCommute_of_equal (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (m : ℕ)
    (ih : KPNestedCommuteBelow hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D
      ε m)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε) (k : ℤ)
    (hm : Δ₁.val.length + Δ₂.val.length ≤ m) (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k))
    (hs : Δ₂.val.start + k = Δ₁.val.start) (hl : Δ₂.val.length = Δ₁.val.length)
    (h2 : 2 ≤ Δ₂.val.length) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ :=
  (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D
    ε).segmentsCommute_of_equal
    (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
      c hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε) ih Δ₁ Δ₂ k hm hrank hk hs
    hl h2

include hH hψ in
/-- For the Kazhdan–Patterson covers, cuspidal segments of the same rank that are not weakly
linked commute, given the base cases `KPSegmentSingletonBaseStatement`. -/
theorem kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase
    (hbase : KPSegmentSingletonBaseStatement.{u})
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε)
    (hrank : Δ₂.val.rank = Δ₁.val.rank) (h : ¬ Δ₁.IsWeaklyLinked Δ₂) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ :=
  kpSegmentsCommute_of_not_isWeaklyLinked_of_base hζ H hH hn hA c hc ψ hψ D hbase
    (kpSegmentsCommute_of_equal hζ H hH hn hA c hc ψ hψ D) ε Δ₁ Δ₂ hrank h

end Family

end Langlands.KazhdanPatterson
