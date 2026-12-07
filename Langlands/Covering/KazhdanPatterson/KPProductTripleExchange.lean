import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep

/-! # Exchanging the factors of a product through a three-block multiplicity condition

The exchange step `KPProductCalculus.exchange` (module `KPProductExchangeStep`) obtains the
irreducibility of `π₁ × π₂` and `π₂ × π₁`, and an isomorphism between them, from multiplicity one
of `ρ ⊗ (Y × π₂)` in the Jacquet module of `ρ × (Y × π₂)`. Here `π₁ ⊂ ρ × Y` and `Y × ρ ↠ π₁`.
`KPProductCalculus.exchangeTriple` replaces that hypothesis by multiplicity one of the
three-block tensor product `ρ ⊗ Y ⊗ π₂` in the Jacquet module of `ρ × Y × π₂` along the shape
`(p, q, t)`. This is the form needed in the induction step of Lapid and Mínguez, Appendix A,
Lemma A.7, when the cuspidal support of `ρ` meets that of `π₂`: the three-block support matrices
are then still diagonal, while the two-block ones for `(ρ, Y × π₂)` need not be.

The step uses Corollary 5.5 of Kaplan, Lapid and Zou for three factors
(`KPProductIrreducibilityCriterionFor.triple`). That in turn uses the reversal of the three-block
shape (`BlockShape.ofTriple_reverse`) and of the triple family
(`blockTripleFamily_rev_heq`). -/

noncomputable section

namespace Langlands

namespace GeneralLinear.BlockShape

/-- Reversing the ordered three-block shape `(a, b, c)` gives the ordered three-block shape
`(c, b, a)`. -/
theorem ofTriple_reverse {n : ℕ} (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = n) (h' : c + b + a = n) :
    (ofTriple a b c ha hb hc h).reverse = ofTriple c b a hc hb ha h' := by
  refine ext_of_size rfl fun i => ?_
  fin_cases i <;> rfl

end GeneralLinear.BlockShape

namespace KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u uT

/-- Reading the triple family `(x, y, z)` in reverse order gives the triple family `(z, y, x)`
on the reversed shape. -/
theorem blockTripleFamily_rev_heq {T : ℕ → Sort uT} {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (h : a + b + d = N) (h' : d + b + a = N) (x : T a) (y : T b) (z : T d) :
    HEq (blockTripleFamily (T := T) hd hb ha h' z y x)
      (fun i : Fin (BlockShape.ofTriple a b d ha hb hd h).reverse.length =>
        blockTripleFamily (T := T) ha hb hd h x y z i.rev) := by
  refine Function.hfunext rfl fun i i' hii' => ?_
  obtain rfl := eq_of_heq hii'
  fin_cases i <;> exact HEq.rfl

section Scalars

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

omit [NeZero n] in
/-- Corollary 5.5 of Kaplan, Lapid and Zou for three irreducible factors, in the language of
`IsKPInducedProduct`. Let `P` be a product of `(x, y, z)` and `Q` a product of `(z, y, x)`, both
at `ω`, and suppose every metaplectic tensor product of `(x, y, z)` for `ω` occurs with
multiplicity one in the Jacquet module of its induction. A nonzero representation of finite
length that is a subrepresentation of `P` and a quotient of `Q` is irreducible. -/
theorem KPProductIrreducibilityCriterionFor.triple
    (hCrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N)
    (h' : d + b + a = N) {x : 𝓡 a} {y : 𝓡 b} {z : 𝓡 d}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P Q π : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h) (by simp)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y z) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple d b a hd hb ha h') (by simp)
      (blockTripleFamily (T := fun s => 𝓡 s) hd hb ha h' z y x) ω Q)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofTriple a b d ha hb hd h) (by simp)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y z) ω)
    (hnt : letI := (D N).topology; Nontrivial π.obj)
    (hfin : letI := (D N).topology; π.obj.HasFiniteLength)
    (hsub : letI := (D N).topology; π.obj.IsSubrepresentation P.obj)
    (hquot : letI := (D N).topology; π.obj.IsQuotient Q.obj) :
    letI := (D N).topology; π.obj.IsIrreducible := by
  obtain ⟨m, τ, hτ, ⟨eP⟩⟩ := hP
  have hQ' := hQ.of_shape_eq (BlockShape.ofTriple_reverse a b d ha hb hd h h').symm (by simp)
    (blockTripleFamily_rev_heq (T := fun s => 𝓡 s) ha hb hd h h' x y z)
  obtain ⟨m', τ', hτ', ⟨eQ⟩⟩ := hQ'
  let := (D N).topology
  exact hCrit N (BlockShape.ofTriple a b d ha hb hd h) (by simp) _
    (blockTripleFamily_isIrreducible ha hb hd h hx hy hz) m m' ω τ τ' hτ hτ' π hnt hfin
    (hsub.trans_iso ((ObjectProperty.ι _).mapIso eP.symm))
    (hquot.trans_iso ((ObjectProperty.ι _).mapIso eQ.symm)) (hmult m τ hτ)

namespace KPProductCalculus

/-- The exchange step for two irreducible factors with a three-block multiplicity condition.

The data are those of `KPProductCalculus.exchange`. `ρ, Y, π₂` are irreducible of ranks
`p, q, t`. `π₁` is irreducible of rank `s₁ = p + q`, a subrepresentation of a product `ρ × Y`
and a quotient of a product `Y × ρ`. `W` is irreducible and a product both of `(ρ, π₂)` and of
`(π₂, ρ)`; `X` is irreducible and a product both of `(Y, π₂)` and of `(π₂, Y)`. `P₁₂` and `P₂₁`
are products of `(π₁, π₂)` and `(π₂, π₁)` at the same character `ω`. Suppose that the
metaplectic tensor products of `(ρ, Y, π₂)` for `ω` occur with multiplicity one in the Jacquet
modules, along `(p, q, t)`, of their inductions. Then `P₁₂` and `P₂₁` are irreducible and
isomorphic.

Let `Q₁` and `Q₆` be the triple products of `(ρ, Y, π₂)` and `(π₂, Y, ρ)` at `ω`.
Induction in stages, the commutations `W` and `X`, and `π₁ ⊂ ρ × Y`, `Y × ρ ↠ π₁` show that `P₁₂`
and `P₂₁` are subrepresentations of `Q₁` and quotients of `Q₆`, as in the proof of
`KPProductCalculus.exchange`. Corollary 5.5 for three factors makes both irreducible. The
uniqueness of the irreducible subrepresentation of `Q₁`, from the same multiplicity one, makes
them isomorphic. -/
theorem exchangeTriple (hcalc : KPProductCalculus hn hA K H c D ε)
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
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p q hp hq h₁) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp hq h₁ ρ Y) ω₁ I₁)
    (hI₁' : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q p hq hp h₁') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hq hp h₁' Y ρ) ω₁' I₁')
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
      (BlockShape.ofTriple p q t hp hq ht (by omega)) (by simp)
      (blockTripleFamily (T := fun s => 𝓡 s) hp hq ht (by omega) ρ Y π₂) ω) :
    (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
      (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁) := by
  have hs₁ : 0 < s₁ := by omega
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
  obtain ⟨hgen, hω⟩ := hcalc.pair_scalar hs₁ ht hN hπ₁ hπ₂ hP₁₂
  have hπ₁s : ∀ z, kpScalarPowerValue π₁ z = kpScalarPowerValue ρ z * kpScalarPowerValue Y z :=
    fun z => (hI₁.kpScalarPowerValue_of_isSubrepresentation hπ₁ hsub z).trans
      ((hcalc.pair_scalar hp hq h₁ hρ hY hI₁).2 z)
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
  have c₁ := (hcalc.assoc.leftTriple hp hq ht h₁ hN hρ hY hπ₂ hπ₁ hI₁ hπ₂₁ hP₁₂ hQ₁).1 hsub
  obtain ⟨e₂⟩ := (hcalc.assoc.rightTriple hp hq ht h₃ hR hρ hY hπ₂ hX hρ₁ hX₁ hRp hQ₁).2.2
    ⟨Iso.refl X⟩
  have c₃ := (hcalc.assoc.leftTriple hq hp ht h₁' hN hY hρ hπ₂ hπ₁ hI₁' hπ₂₁ hP₁₂ hQ₂).2.1 hquot
  obtain ⟨e₄⟩ := (hcalc.assoc.rightTriple hq hp ht h₂ hYW hY hρ hπ₂ hW hY₁ hW₁ hYWp hQ₂).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₅⟩ := (hcalc.assoc.rightTriple hq ht hp h₂' hYW hY hπ₂ hρ hW hY₁ hW₂ hYWp hQ₃).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₆⟩ := (hcalc.assoc.leftTriple hq ht hp h₃ hR' hY hπ₂ hρ hX hX₁ hρ₁ hR'p hQ₃).2.2
    ⟨Iso.refl X⟩
  have c₇ := (hcalc.assoc.rightTriple ht hp hq h₁ hN' hπ₂ hρ hY hπ₁ hπ₂₁ hI₁ hP₂₁ hQ₄).1 hsub
  obtain ⟨e₈⟩ := (hcalc.assoc.leftTriple ht hp hq h₂' hWY hπ₂ hρ hY hW hW₂ hY₁ hWYp hQ₄).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₉⟩ := (hcalc.assoc.leftTriple hp ht hq h₂ hWY hρ hπ₂ hY hW hW₁ hY₁ hWYp hQ₅).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₁₀⟩ := (hcalc.assoc.rightTriple hp ht hq h₃' hR hρ hπ₂ hY hX hρ₁ hX₂ hRp hQ₅).2.2
    ⟨Iso.refl X⟩
  have c₁₁ := (hcalc.assoc.rightTriple ht hq hp h₁' hN' hπ₂ hY hρ hπ₁ hπ₂₁ hI₁' hP₂₁ hQ₆).2.1
    hquot
  obtain ⟨e₁₂⟩ := (hcalc.assoc.leftTriple ht hq hp h₃' hR' hπ₂ hY hρ hX hX₂ hρ₁ hR'p hQ₆).2.2
    ⟨Iso.refl X⟩
  let := (D N).topology
  have hsub₁₂ : P₁₂.obj.IsSubrepresentation Q₁.obj := c₁
  have hquot₁₂ : P₁₂.obj.IsQuotient Q₆.obj :=
    c₃.trans_iso ((ObjectProperty.ι _).mapIso (e₄.symm ≪≫ e₅ ≪≫ e₆.symm ≪≫ e₁₂))
  have hsub₂₁ : P₂₁.obj.IsSubrepresentation Q₁.obj :=
    c₇.trans_iso ((ObjectProperty.ι _).mapIso (e₈.symm ≪≫ e₉ ≪≫ e₁₀.symm ≪≫ e₂))
  have hquot₂₁ : P₂₁.obj.IsQuotient Q₆.obj := c₁₁
  -- irreducibility by Corollary 5.5 for the three-block shape `(p, q, t)`
  have hirr₁₂ : P₁₂.obj.IsIrreducible :=
    hcalc.criterion.triple hp hq ht (by omega) (by omega) hρ hY hπ₂ hQ₁ hQ₆ hmult
      (hP₁₂.nontrivial hN0) hP₁₂.hasFiniteLength hsub₁₂ hquot₁₂
  have hirr₂₁ : P₂₁.obj.IsIrreducible :=
    hcalc.criterion.triple hp hq ht (by omega) (by omega) hρ hY hπ₂ hQ₁ hQ₆ hmult
      (hP₂₁.nontrivial hN0) hP₂₁.hasFiniteLength hsub₂₁ hquot₂₁
  -- the isomorphism from the uniqueness of the irreducible subrepresentation of `ρ × Y × π₂`
  obtain ⟨m, τ, hτ, ⟨eQ⟩⟩ := hQ₁
  obtain ⟨S, -, -, huniq, -⟩ := kpNormalizedInduction_socle_of_jacquetMultiplicityOne _ (D N)
    hn ε _ τ hτ.1 (hmult m τ hτ)
  obtain ⟨f₁⟩ := huniq P₁₂.obj hirr₁₂ (hsub₁₂.trans_iso ((ObjectProperty.ι _).mapIso eQ.symm))
  obtain ⟨f₂⟩ := huniq P₂₁.obj hirr₂₁ (hsub₂₁.trans_iso ((ObjectProperty.ι _).mapIso eQ.symm))
  exact ⟨hirr₁₂, hirr₂₁, ⟨ObjectProperty.isoMk _ (f₁ ≪≫ f₂.symm)⟩⟩

end KPProductCalculus

end Scalars

end KazhdanPatterson

end Langlands
