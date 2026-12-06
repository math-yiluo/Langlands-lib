import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep

/-! # Exchanging the factors of a product: the mirrored form

The mirror image of `KPProductCalculus.exchange`: if `π₁` is an irreducible subrepresentation of
`Y × ρ` and an irreducible quotient of `ρ × Y`, and the products `ρ × π₂`, `π₂ × ρ`, `Y × π₂`,
`π₂ × Y` are irreducible with `ρ × π₂ ≅ π₂ × ρ` and `Y × π₂ ≅ π₂ × Y`, then multiplicity one of
`(Y × π₂) ⊗ ρ` in the Jacquet module of `(Y × π₂) × ρ` makes `π₁ × π₂` and `π₂ × π₁` irreducible
and isomorphic (`KPProductCalculus.exchangeMirror`). In the proof of Lapid and Mínguez, 2016,
Lemma A.7, this is the step that removes the end `ρν^b` of a segment `[a, b]_ρ`, where
`exchange` removes its beginning.

`IsKPCommutingProduct … x y ω W` says that `W` is an irreducible product of `x` and `y` in both
orders at `ω`, the form of the hypotheses on `W` and `X` in both exchange steps;
`IsKPCommutingProduct.of_iso` obtains it from their conclusion. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

variable (hn hA K H c D ε) in
/-- `W` is an irreducible product of `x` and `y` in both orders at the central character `ω`:
it is irreducible, a product of `(x, y)` and a product of `(y, x)`, both at `ω`. This is the
form in which `KPProductCalculus.exchange` and `KPProductCalculus.exchangeMirror` take their
hypotheses on `W` and `X`. -/
def IsKPCommutingProduct {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (h' : b + a = N) (x : 𝓡 a) (y : 𝓡 b) (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ)
    (W : 𝓡 N) : Prop :=
  (letI := (D N).topology; W.obj.IsIrreducible) ∧
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω W ∧
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha h' y x) ω W

omit [NeZero n] in
/-- If `P₁₂` is a product of `(x, y)` and `P₂₁` a product of `(y, x)` at the same character,
`P₁₂` is irreducible and `P₁₂ ≅ P₂₁`, then `P₁₂` is an irreducible product of `x` and `y` in
both orders. This turns the conclusion of `KPProductCalculus.exchange` and
`KPProductCalculus.exchangeMirror` into `IsKPCommutingProduct`. -/
theorem IsKPCommutingProduct.of_iso {a b N : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N}
    {h' : b + a = N} {x : 𝓡 a} {y : 𝓡 b} {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    {P₁₂ P₂₁ : 𝓡 N}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P₁₂)
    (hP₂₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha h' y x) ω P₂₁)
    (hirr : letI := (D N).topology; P₁₂.obj.IsIrreducible) (e : P₁₂ ≅ P₂₁) :
    IsKPCommutingProduct hn hA K H c D ε ha hb h h' x y ω P₁₂ :=
  ⟨hirr, hP₁₂, hP₂₁.of_iso e.symm⟩

namespace KPProductCalculus

/-- The mirrored exchange step for two irreducible factors.

Let `ρ, Y, π₂` be irreducible of ranks `p, q, t` and let `π₁` be irreducible of rank
`s₁ = p + q`, a subrepresentation of a product `Y × ρ` and a quotient of a product `ρ × Y`
(at any central characters). Let `W` (rank `s₂ = p + t`) be irreducible and a product both of
`(ρ, π₂)` and of `(π₂, ρ)`, and let `X` (rank `s₃ = q + t`) be irreducible and a product both of
`(Y, π₂)` and of `(π₂, Y)`. Let `P₁₂` and `P₂₁` be products of `(π₁, π₂)` and `(π₂, π₁)` at the
same character `ω`, and suppose that the metaplectic tensor products of `(X, ρ)` for `ω` occur
with multiplicity one in the Jacquet modules of their inductions. Then `P₁₂` and `P₂₁` are
irreducible and isomorphic.

Both `P₁₂` and `P₂₁` are subrepresentations of `X × ρ` and quotients of `ρ × X`, by induction in
stages through the triple products of `ρ, Y, π₂` in the orders `(Y, ρ, π₂)`, `(Y, π₂, ρ)`,
`(π₂, Y, ρ)`, `(ρ, Y, π₂)`, `(π₂, ρ, Y)` and `(ρ, π₂, Y)`. Corollary 5.5 of Kaplan, Lapid and Zou
then shows that both are irreducible, and the uniqueness of the irreducible subrepresentation of
`X × ρ` shows that they are isomorphic. -/
theorem exchangeMirror (hcalc : KPProductCalculus hn hA K H c D ε)
    {p q t s₁ s₂ s₃ N : ℕ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (h₁ : p + q = s₁) (h₁' : q + p = s₁) (h₂ : p + t = s₂) (h₂' : t + p = s₂)
    (h₃ : q + t = s₃) (h₃' : t + q = s₃) (hN : s₁ + t = N) (hN' : t + s₁ = N)
    {ρ : 𝓡 p} {Y : 𝓡 q} {π₂ : 𝓡 t} {π₁ I₁ I₁' : 𝓡 s₁} {W : 𝓡 s₂} {X : 𝓡 s₃}
    (hρ : letI := (D p).topology; ρ.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible)
    (hπ₂ : letI := (D t).topology; π₂.obj.IsIrreducible)
    (hπ₁ : letI := (D s₁).topology; π₁.obj.IsIrreducible)
    (hW : letI := (D s₂).topology; W.obj.IsIrreducible)
    (hX : letI := (D s₃).topology; X.obj.IsIrreducible)
    {ω₁ ω₁' : Subgroup.center (𝒢 s₁).Extension →* ℂˣ}
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q p hq hp h₁') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hq hp h₁' Y ρ) ω₁ I₁)
    (hI₁' : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p q hp hq h₁) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp hq h₁ ρ Y) ω₁' I₁')
    (hsub : letI := (D s₁).topology; π₁.obj.IsSubrepresentation I₁.obj)
    (hquot : letI := (D s₁).topology; π₁.obj.IsQuotient I₁'.obj)
    {ωW : Subgroup.center (𝒢 s₂).Extension →* ℂˣ}
    (hW₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p t hp ht h₂) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp ht h₂ ρ π₂) ωW W)
    (hW₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t p ht hp h₂') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ht hp h₂' π₂ ρ) ωW W)
    {ωX : Subgroup.center (𝒢 s₃).Extension →* ℂˣ}
    (hX₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q t hq ht h₃) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hq ht h₃ Y π₂) ωX X)
    (hX₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t q ht hq h₃') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ht hq h₃' π₂ Y) ωX X)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P₁₂ P₂₁ : 𝓡 N}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair s₁ t (by omega) ht hN)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) (by omega) ht hN π₁ π₂) ω P₁₂)
    (hP₂₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t s₁ ht (by omega) hN')
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) ht (by omega) hN' π₂ π₁) ω P₂₁)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofPair s₃ p (by omega) hp (by omega)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) (by omega) hp (by omega) X ρ) ω) :
    (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
      (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁) := by
  have hs₂ : 0 < s₂ := by omega
  have hs₃ : 0 < s₃ := by omega
  have hR : p + s₃ = N := by omega
  have hR' : s₃ + p = N := by omega
  have hYW : q + s₂ = N := by omega
  have hWY : s₂ + q = N := by omega
  have hN0 : 0 < N := by omega
  -- one-block self products
  obtain ⟨ωρ, hρ₁⟩ := hcalc.exists_oneBlock_self hp hρ
  obtain ⟨ωY, hY₁⟩ := hcalc.exists_oneBlock_self hq hY
  obtain ⟨ωπ, hπ₂₁⟩ := hcalc.exists_oneBlock_self ht hπ₂
  -- scalar values
  obtain ⟨hgen, hω⟩ := hcalc.pair_scalar (by omega) ht hN hπ₁ hπ₂ hP₁₂
  have hπ₁s : ∀ z, kpScalarPowerValue π₁ z = kpScalarPowerValue ρ z * kpScalarPowerValue Y z :=
    fun z => ((hI₁.kpScalarPowerValue_of_isSubrepresentation hπ₁ hsub z).trans
      ((hcalc.pair_scalar hq hp h₁' hY hρ hI₁).2 z)).trans (mul_comm _ _)
  have hWs : ∀ z, kpScalarPowerValue W z = kpScalarPowerValue ρ z * kpScalarPowerValue π₂ z :=
    fun z => (hW₁.kpScalarPowerValue_of_isSubrepresentation hW
      (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hp ht h₂ hρ hπ₂ hW₁).2 z)
  have hXs : ∀ z, kpScalarPowerValue X z = kpScalarPowerValue Y z * kpScalarPowerValue π₂ z :=
    fun z => (hX₁.kpScalarPowerValue_of_isSubrepresentation hX
      (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hq ht h₃ hY hπ₂ hX₁).2 z)
  -- the products at `ω`
  obtain ⟨Q₁, hQ₁⟩ := hcalc.exists_triple hp hq ht (by omega) hρ hY hπ₂ hgen
    fun z => by rw [hω, hπ₁s]
  obtain ⟨Q₂, hQ₂⟩ := hcalc.exists_triple hq hp ht (by omega) hY hρ hπ₂ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₃, hQ₃⟩ := hcalc.exists_triple hq ht hp (by omega) hY hπ₂ hρ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₄, hQ₄⟩ := hcalc.exists_triple ht hp hq (by omega) hπ₂ hρ hY hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₅, hQ₅⟩ := hcalc.exists_triple hp ht hq (by omega) hρ hπ₂ hY hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₆, hQ₆⟩ := hcalc.exists_triple ht hq hp (by omega) hπ₂ hY hρ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨R, hRp⟩ := hcalc.exists_pair hp hs₃ hR hρ hX hgen
    fun z => by rw [hω, hπ₁s, hXs]; ring
  obtain ⟨R', hR'p⟩ := hcalc.exists_pair hs₃ hp hR' hX hρ hgen
    fun z => by rw [hω, hπ₁s, hXs]; ring
  obtain ⟨YW, hYWp⟩ := hcalc.exists_pair hq hs₂ hYW hY hW hgen
    fun z => by rw [hω, hπ₁s, hWs]; ring
  obtain ⟨WY, hWYp⟩ := hcalc.exists_pair hs₂ hq hWY hW hY hgen
    fun z => by rw [hω, hπ₁s, hWs]; ring
  -- the twelve applications of induction in stages
  have c₁ := (hcalc.assoc.leftTriple hp hq ht h₁ hN hρ hY hπ₂ hπ₁ hI₁' hπ₂₁ hP₁₂ hQ₁).2.1 hquot
  obtain ⟨e₂⟩ := (hcalc.assoc.rightTriple hp hq ht h₃ hR hρ hY hπ₂ hX hρ₁ hX₁ hRp hQ₁).2.2
    ⟨Iso.refl X⟩
  have c₃ := (hcalc.assoc.leftTriple hq hp ht h₁' hN hY hρ hπ₂ hπ₁ hI₁ hπ₂₁ hP₁₂ hQ₂).1 hsub
  obtain ⟨e₄⟩ := (hcalc.assoc.rightTriple hq hp ht h₂ hYW hY hρ hπ₂ hW hY₁ hW₁ hYWp hQ₂).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₅⟩ := (hcalc.assoc.rightTriple hq ht hp h₂' hYW hY hπ₂ hρ hW hY₁ hW₂ hYWp hQ₃).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₆⟩ := (hcalc.assoc.leftTriple hq ht hp h₃ hR' hY hπ₂ hρ hX hX₁ hρ₁ hR'p hQ₃).2.2
    ⟨Iso.refl X⟩
  have c₇ := (hcalc.assoc.rightTriple ht hp hq h₁ hN' hπ₂ hρ hY hπ₁ hπ₂₁ hI₁' hP₂₁ hQ₄).2.1
    hquot
  obtain ⟨e₈⟩ := (hcalc.assoc.leftTriple ht hp hq h₂' hWY hπ₂ hρ hY hW hW₂ hY₁ hWYp hQ₄).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₉⟩ := (hcalc.assoc.leftTriple hp ht hq h₂ hWY hρ hπ₂ hY hW hW₁ hY₁ hWYp hQ₅).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₁₀⟩ := (hcalc.assoc.rightTriple hp ht hq h₃' hR hρ hπ₂ hY hX hρ₁ hX₂ hRp hQ₅).2.2
    ⟨Iso.refl X⟩
  have c₁₁ := (hcalc.assoc.rightTriple ht hq hp h₁' hN' hπ₂ hY hρ hπ₁ hπ₂₁ hI₁ hP₂₁ hQ₆).1 hsub
  obtain ⟨e₁₂⟩ := (hcalc.assoc.leftTriple ht hq hp h₃' hR' hπ₂ hY hρ hX hX₂ hρ₁ hR'p hQ₆).2.2
    ⟨Iso.refl X⟩
  let := (D N).topology
  have hsub₁₂ : P₁₂.obj.IsSubrepresentation R'.obj :=
    c₃.trans_iso ((ObjectProperty.ι _).mapIso (e₄.symm ≪≫ e₅ ≪≫ e₆.symm))
  have hquot₁₂ : P₁₂.obj.IsQuotient R.obj :=
    c₁.trans_iso ((ObjectProperty.ι _).mapIso e₂.symm)
  have hsub₂₁ : P₂₁.obj.IsSubrepresentation R'.obj :=
    c₁₁.trans_iso ((ObjectProperty.ι _).mapIso e₁₂.symm)
  have hquot₂₁ : P₂₁.obj.IsQuotient R.obj :=
    c₇.trans_iso ((ObjectProperty.ι _).mapIso (e₈.symm ≪≫ e₉ ≪≫ e₁₀.symm))
  -- irreducibility by Corollary 5.5
  have hirr₁₂ : P₁₂.obj.IsIrreducible :=
    hcalc.criterion.pair hs₃ hp hR' hR hX hρ hR'p hRp hmult (hP₁₂.nontrivial hN0)
      hP₁₂.hasFiniteLength hsub₁₂ hquot₁₂
  have hirr₂₁ : P₂₁.obj.IsIrreducible :=
    hcalc.criterion.pair hs₃ hp hR' hR hX hρ hR'p hRp hmult (hP₂₁.nontrivial hN0)
      hP₂₁.hasFiniteLength hsub₂₁ hquot₂₁
  -- the isomorphism from the uniqueness of the irreducible subrepresentation of `X × ρ`
  obtain ⟨m, τ, hτ, ⟨eR⟩⟩ := hR'p
  obtain ⟨S, -, -, huniq, -⟩ := kpNormalizedInduction_socle_of_jacquetMultiplicityOne _ (D N)
    hn ε _ τ hτ.1 (hmult m τ hτ)
  obtain ⟨f₁⟩ := huniq P₁₂.obj hirr₁₂ (hsub₁₂.trans_iso ((ObjectProperty.ι _).mapIso eR.symm))
  obtain ⟨f₂⟩ := huniq P₂₁.obj hirr₂₁ (hsub₂₁.trans_iso ((ObjectProperty.ι _).mapIso eR.symm))
  exact ⟨hirr₁₂, hirr₂₁, ⟨ObjectProperty.isoMk _ (f₁ ≪≫ f₂.symm)⟩⟩

end KPProductCalculus

end Langlands.KazhdanPatterson
