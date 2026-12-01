import Langlands.BushnellKutzko.GLMaximalSimpleTypeLabelBoundStatement
import Langlands.BushnellKutzko.MaximalTypeCuspidalLabels
import Langlands.BushnellKutzko.PairConjugacyEquivalences
import Langlands.BushnellKutzko.SimpleCharacterLabelBoundProof
import Langlands.BushnellKutzko.SimpleTypeAdditiveCharacter
import Langlands.BushnellKutzko.SimpleTypeTransportProof
import Langlands.BushnellKutzko.SimpleTypesOverCharacterConjugationProof
import Langlands.BushnellKutzko.SimpleTypesOverCharacterCoverProof

/-! # Positive-depth labels for maximal simple types -/

noncomputable section

open ValuativeRel IsLocalRing Langlands.FiniteGeneralLinear Langlands.FieldTheory
open Langlands.Group.RelativeWeyl Langlands.Henniart.Numerical

namespace Langlands.BushnellKutzko

universe uF uV uE uρ

section RelativeRank

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {E : Type uE} [Field E] [Algebra F E] [Module E V]
  [IsScalarTower F E V] [FiniteDimensional F E]

private theorem natCard_subfieldResidueField :
    Nat.card (ResidueField (subfieldIntegers F E)) =
      (Nat.card 𝓀[F]) ^ subfieldResidueDegree F E := by
  let := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isLocalHom F E
  rw [subfieldResidueDegree_eq_finrank (F := F) E]
  exact Module.natCard_eq_pow_finrank

/-- The first relative layer over `k_E` has rank `(dim_F V / period) / [k_E : k_F]`. -/
private theorem relativeLayerRank (L : LatticeChain 𝒪[F] F V) (hP : IsPrincipalOrder L.order)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    let := subfieldIntegers_isDiscreteValuationRing F E
    let C := L.subfieldChain E hE
    let k := ResidueField (subfieldIntegers F E)
    0 < Module.finrank k (C.Layer 0) ∧
      Module.finrank k (C.Layer 0) = (Module.finrank F V / L.period) / subfieldResidueDegree F E := by
  dsimp only
  let := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isLocalHom F E
  let C := L.subfieldChain E hE
  let k := ResidueField (subfieldIntegers F E)
  let : Finite k := L.finite_subfieldResidueField E
  let := C.finite_layer 0
  let := C.layer_nontrivial 0
  obtain ⟨L', ho, hP'⟩ := hP
  obtain ⟨s, hs⟩ := LatticeChain.exists_indexShift_of_order_eq ho
  have hP₀ : L.IsPrincipal := by
    intro i j
    rw [hs, hs, hs, hs, add_right_comm i 1 s, add_right_comm j 1 s]
    exact hP' (i + s) (j + s)
  have hcard : Nat.card (C.Layer 0) =
      (L.lattice 1).toAddSubgroup.relIndex (L.lattice 0).toAddSubgroup :=
    C.natCard_interval_eq_relIndex 0 (0 + 1)
  have hpow : (Nat.card (C.Layer 0)) ^ L.period = (Nat.card 𝓀[F]) ^ Module.finrank F V := by
    rw [hcard, ← L.relIndex_lattice_natCast_of_isPrincipal hP₀, ← L.natCard_interval_eq_relIndex,
      L.natCard_interval_period]
  rw [Module.natCard_eq_pow_finrank (K := k), natCard_subfieldResidueField (F := F) (E := E),
    ← pow_mul, ← pow_mul] at hpow
  have hdim := Nat.pow_right_injective (Finite.one_lt_card (α := 𝓀[F])) hpow
  have hd : 0 < subfieldResidueDegree F E := by
    rw [subfieldResidueDegree_eq_finrank (F := F) E]
    exact Module.finrank_pos
  refine ⟨Module.finrank_pos, ?_⟩
  rw [← hdim, ← mul_assoc, Nat.mul_div_cancel _ L.period_pos, mul_comm, Nat.mul_div_cancel _ hd]

end RelativeRank

section OnPrincipalOrder

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

local notation "V" => (Fin N → F)
local notation "G" => (Module.End F V)ˣ
local notation "Chain" => LatticeChain 𝒪[F] F V
local notation "S₀" => Stratum 𝒪[F] F V
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0
private structure MaximalTypeAtOrder (ψ : AddChar F ℂ) (L : Chain) (m : ℕ)
    (x : GLRepresentationPair.{uF, uρ} N F) where
  conjugator : G
  stratum : S₀
  sequence : stratum.DefiningSequenceChoice
  character : H[stratum,sequence] →* ℂˣ
  order_eq : stratum.chain.order = L.order
  level_eq : stratum.n = (m : ℤ)
  typeData : IsSimpleTypeDataOver ψ stratum sequence 1 character
    (conjRepresentation conjugator (glRepresentationToAut x.2))

private theorem exists_maximalTypeAtOrder {ψ : AddChar F ℂ} {t m : ℕ}
    (L : Chain) (hψ : IsBKAdditiveCharacter ψ)
    (hL : L.IsPrincipal) (ht : L.period = t) (x : glMaximalSimpleTypesAt.{uF, uρ} N F t m) :
    Nonempty (MaximalTypeAtOrder ψ L m x.val) := by
  obtain ⟨χ, S, q, hper, hn, hdata⟩ := x.property
  obtain ⟨T, qT, θT, hchain, hnT, hT⟩ := exists_isSimpleTypeDataOver_of_additiveCharacter hψ S q hdata
  have hP : IsPrincipalOrder T.chain.order := hT.2.2.1
  have hperT : T.chain.period = L.period := by rw [hchain, hper, ht]
  obtain ⟨g, hg⟩ := T.chain.exists_order_eq_of_isPrincipalOrder L hP ⟨L, rfl, hL⟩ hperT
  obtain ⟨U, qU, θU, hchainU, hnU, _, _, _, hU⟩ :=
    isSimpleTypeDataOver_conj ψ g (glRepresentationToAut x.val.2) T qT 1 θT hT
  exact ⟨⟨g, U, qU, θU, (congrArg LatticeChain.order hchainU).trans hg,
    hnU.trans (hnT.trans hn), hU⟩⟩

private def MaximalTypeAtOrder.characterPair {ψ : AddChar F ℂ} {L : Chain} {m : ℕ}
    {x : GLRepresentationPair.{uF, uρ} N F} (D : MaximalTypeAtOrder ψ L m x) :
    CharacterPair G :=
  ⟨H[D.stratum,D.sequence], D.character⟩

private theorem MaximalTypeAtOrder.exists_characterStratum {ψ : AddChar F ℂ} {L : Chain}
    {m : ℕ} {x : GLRepresentationPair.{uF, uρ} N F} (D : MaximalTypeAtOrder ψ L m x) :
    ∃ U : SimpleStratumAt L (m : ℤ) 0,
      U.val.b = D.stratum.b ∧ D.characterPair ∈ simpleCharacterPairs ψ U.val 0 := by
  let S := D.stratum
  let q := D.sequence
  obtain ⟨_, hr, _, hS, _, hθ, _⟩ := D.typeData
  let T := S.withChainAndLevel L (m : ℤ) D.order_eq.symm D.level_eq.symm
  let qT := q.withChainAndLevel L (m : ℤ) D.order_eq.symm D.level_eq.symm
  have hT : T.IsSimple := S.isSimple_withChainAndLevel L (m : ℤ) D.order_eq.symm D.level_eq.symm hS
  have hchar : ∃ θ ∈ C[ψ,T,qT], D.characterPair = ⟨_, θ⟩ := by
    change ∃ θ ∈ simpleCharacters ψ L (m : ℤ) S.b q.tail 0, D.characterPair = ⟨_, θ⟩
    rw [← D.level_eq]
    exact exists_simpleCharacter_of_order_eq ψ D.order_eq S.n S.b q.tail 0 hθ
  obtain ⟨θ, hθT, hpair⟩ := hchar
  refine ⟨⟨T, rfl, rfl, hr, hT⟩, rfl, ?_⟩
  rw [hpair]
  exact Set.mem_iUnion.mpr ⟨qT, Set.mem_image_of_mem _ hθT⟩

private theorem MaximalTypeAtOrder.ramificationIndex {ψ : AddChar F ℂ} {L : Chain} {m : ℕ}
    {x : GLRepresentationPair.{uF, uρ} N F} (D : MaximalTypeAtOrder ψ L m x) :
    elementRamificationIndex F D.stratum.b = L.period := by
  obtain ⟨_, _, _, hS, he, _⟩ := D.typeData
  let E := elementAlgebra D.stratum.b
  let : Field E := hS.1.1.fst.toField
  let := D.stratum.chain.finiteDimensional_subfield E
  have h := D.stratum.chain.subfieldChain_period_mul_ramification hS.1.1.snd
  dsimp only at h he
  rw [← he, one_mul, LatticeChain.period_eq_of_order_eq D.order_eq] at h
  rw [elementRamificationIndex, dite_eq_left hS.1.1.fst]
  exact h

private theorem MaximalTypeAtOrder.exists_representation {ψ : AddChar F ℂ} {L : Chain} {m : ℕ}
    {x : GLRepresentationPair.{uF, uρ} N F} (D : MaximalTypeAtOrder ψ L m x) :
    ∃ τ : Rep.{0} ℂ J[D.stratum,D.sequence],
      IsSimpleTypeOver ψ D.stratum D.sequence D.character τ.ρ ∧
      AreConjugatePairs (glRepresentationToAut x.2) τ.ρ := by
  obtain ⟨hψ, hr, hP, hS, he, hθ, dη, η, hη, dκ, κ, hκ, f, d, σ₀, hσ₀, hc, b, φ, hφ,
    dσ, σ, hσ, ht, hσU, hp⟩ := D.typeData
  refine ⟨Rep.of (κ.tprod σ), ⟨1, hψ, hr, hP, hS, he, hθ, dη, η, hη, dκ, κ, hκ, f, d, σ₀,
    hσ₀, hc, b, φ, hφ, dσ, σ, hσ, ht, hσU, ?_⟩, ⟨D.conjugator, hp⟩⟩
  exact ⟨rfl, ⟨Representation.Equiv.refl _⟩⟩

private theorem MaximalTypeAtOrder.exists_representationOver {ψ : AddChar F ℂ} {L : Chain} {m : ℕ}
    {x y : GLRepresentationPair.{uF, uρ} N F} (D₁ : MaximalTypeAtOrder ψ L m x)
    (D₂ : MaximalTypeAtOrder ψ L m y) (hN : 1 ≤ Module.finrank F V)
    (hconj : CharacterPair.AreConjugateBy (L.unitFiltration 0) D₁.characterPair D₂.characterPair) :
    ∃ τ : Rep.{0} ℂ J[D₂.stratum,D₂.sequence],
      IsSimpleTypeOver ψ D₂.stratum D₂.sequence D₂.character τ.ρ ∧
      AreConjugatePairs (glRepresentationToAut x.2) τ.ρ := by
  obtain ⟨τ, hτ, hτc⟩ := D₁.exists_representation
  obtain ⟨hψ, hr₁, hP, hS₁, _, hθ₁, _⟩ := D₁.typeData
  obtain ⟨_, hr₂, _, hS₂, _, hθ₂, _⟩ := D₂.typeData
  obtain ⟨z, hz⟩ := hconj
  let u : D₁.stratum.chain.unitFiltration 0 := ⟨z.val, by
    rw [LatticeChain.unitFiltration_eq_of_order_eq D₁.order_eq]
    exact z.property⟩
  obtain ⟨hJ, htransport⟩ :=
    simpleTypesOverCharacterConjugation.{uF, uF, 0} F V ψ hψ hN
      D₁.stratum D₂.stratum D₁.sequence D₂.sequence hS₁ hS₂ hr₁ hr₂
      (D₁.level_eq.trans D₂.level_eq.symm) (D₁.order_eq.trans D₂.order_eq.symm) hP
      D₁.character hθ₁ D₂.character hθ₂ u hz.symm
  let τ' := (conjRepresentation (u : G)⁻¹ τ.ρ).comp (MulEquiv.subgroupCongr hJ).toMonoidHom
  have hc : AreConjugatePairs τ.ρ τ' :=
    ⟨(u : G)⁻¹, hJ.symm, ⟨Representation.Equiv.refl τ'⟩⟩
  exact ⟨Rep.of τ', htransport τ.V τ.ρ hτ, hτc.trans hc⟩

private theorem exists_polynomialLabelsOnFiber {ψ : AddChar F ℂ} {L : Chain} {m : ℕ}
    {I : Type*} (r : I → GLRepresentationPair.{uF, uρ} N F)
    (D : ∀ x, MaximalTypeAtOrder ψ L m (r x)) (hN : 1 ≤ Module.finrank F V)
    (x₀ : I) (p : Label (Nat.card 𝓀[F]))
    (hd : p.d = elementResidueDegree F (D x₀).stratum.b)
    (hconj : ∀ x, CharacterPair.AreConjugateBy (L.unitFiltration 0)
      (D x).characterPair (D x₀).characterPair) :
    ∃ φ : I → FieldPolynomial (Nat.card 𝓀[F]),
      (∀ x, ((φ x).exponent : ℕ) = p.d ∧
        (φ x).poly ∈ irreduciblePolynomialLabels (p.f (N / L.period))
          (polarExtensionField (labelFieldSize (Nat.card 𝓀[F])) (φ x).exponent)) ∧
      (∀ x y, φ x = φ y → AreConjugatePairs (r x).2.representation (r y).2.representation) := by
  let S := (D x₀).stratum
  let q := (D x₀).sequence
  let θ := (D x₀).character
  obtain ⟨hψ, hr, hP, hS, _, hθ, _⟩ := (D x₀).typeData
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : IsScalarTower F E V := ⟨fun _ _ _ => rfl⟩
  let := S.chain.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isLocalHom F E
  let k := ResidueField (subfieldIntegers F E)
  let : Finite k := S.chain.finite_subfieldResidueField E
  let C := S.chain.subfieldChain E hS.1.1.snd
  let f := Module.finrank k (C.Layer 0)
  obtain ⟨hfpos, hf⟩ := relativeLayerRank (E := E) S.chain hP hS.1.1.snd
  have hdegree : p.d = subfieldResidueDegree F E := by
    rw [hd, elementResidueDegree, dite_eq_left hS.1.1.fst]
  have hperiod : S.chain.period = L.period := LatticeChain.period_eq_of_order_eq (D x₀).order_eq
  have hf' : f = p.f (N / L.period) := by
    simpa only [Label.f, ← hdegree, hperiod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hf
  have hdpos : 0 < p.d := by
    rw [hdegree, subfieldResidueDegree_eq_finrank (F := F) E]
    exact Module.finrank_pos
  let d : ℕ+ := ⟨p.d, hdpos⟩
  have hk : Nat.card k = (Nat.card 𝓀[F]) ^ (d : ℕ) := by
    rw [natCard_subfieldResidueField (F := F) (E := E), ← hdegree]
    rfl
  have hq := SimpleStratumLabel.isPrimePow_natCard_residueField (F := F)
  obtain ⟨ι⟩ := exists_cuspidalLabelEmbedding.{uF, 0} (k := k) hfpos hq d hk
  obtain ⟨Λ, _, hΛequiv, hΛcover⟩ :=
    simpleTypesOverCharacterCover.{uF, uF, 0, 0, 0} F V ψ hψ hN S q hS hr hP θ hθ
  have hcuspidal (x : I) : ∃ c : CuspidalRep.{uF, 0} f k,
      AreConjugatePairs (glRepresentationToAut (r x).2) (Λ c).ρ := by
    obtain ⟨τ, hτ, hτc⟩ := (D x).exists_representationOver (D x₀) hN (hconj x)
    obtain ⟨c, h⟩ := hΛcover τ hτ
    have hiso : IsPairIsomorphic τ.ρ (Λ c).ρ := ⟨rfl, h⟩
    exact ⟨c, hτc.trans hiso.areConjugatePairs⟩
  choose c hc using hcuspidal
  let φ (x : I) : FieldPolynomial (Nat.card 𝓀[F]) := ⟨d, (ι (c x).isoClass).val⟩
  refine ⟨φ, fun x => ⟨rfl, ?_⟩, ?_⟩
  · rw [← hf']
    exact (ι (c x).isoClass).property
  · intro x y heq
    have hpoly := eq_of_heq (FieldPolynomial.mk.inj heq).2
    have hclass : (c x).isoClass = (c y).isoClass := ι.injective (Subtype.ext hpoly)
    have h := hΛequiv (c x) (c y) (((c x).isoClass_eq_iff (c y)).mp hclass)
    have hiso : IsPairIsomorphic (Λ (c x)).ρ (Λ (c y)).ρ := ⟨rfl, h⟩
    exact areConjugatePairs_of_glRepresentationToAut
      ((hc x).trans (hiso.areConjugatePairs.trans (hc y).symm))

/-- On each fixed positive level and period, maximal simple types admit extended labels
with conjugate pairs in every fiber and last ramification entry one. -/
theorem exists_maximalPositiveDepthLabelMap (hN : 1 ≤ N) {t m : ℕ} (hm : 1 ≤ m) :
    let T := glMaximalSimpleTypesAt.{uF, uρ} N F t m
    ∃ ℓ : T → extendedLabelSet m t (N / t) (Nat.card 𝓀[F]),
      (∀ x, (ℓ x).val.1.e = 1) ∧
      (∀ x y, ℓ x = ℓ y → AreConjugatePairs x.val.2.representation y.val.2.representation) := by
  classical
  intro T
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨x₀⟩ := hT
  obtain ⟨ψ, S, q, hperiod, _, hdata⟩ := x₀.property
  have hψ := hdata.1
  obtain ⟨L, horder, hL⟩ := hdata.2.2.1
  have ht : L.period = t := (LatticeChain.period_eq_of_order_eq horder).trans hperiod
  let D (x : T) := (exists_maximalTypeAtOrder L hψ hL ht x).some
  choose U hU hchar using fun x : T => (D x).exists_characterStratum
  let Q (x : T) : simpleCharacterPairsAt ψ L (m : ℤ) 0 :=
    ⟨(D x).characterPair, Set.mem_iUnion.mpr ⟨U x, hchar x⟩⟩
  have hdim : Module.finrank F V = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hN' : 1 ≤ Module.finrank F V := by rwa [hdim]
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨σ, hσ, hinv⟩ := simpleCharacterLabelBound.{uF, uF} F V ψ hψ hN' L hL (m : ℤ) 0 hm'
  let qF := Nat.card 𝓀[F]
  let B := bottomLabelSet m L.period (N / L.period) qF
  let p (x : T) : B :=
    ⟨(σ (Q x)).val, by
      simpa only [B, qF, bottomLabelSet, Int.toNat_natCast, hdim] using (σ (Q x)).property⟩
  have hd (x : T) : (p x).val.d = elementResidueDegree F (D x).stratum.b :=
    (hinv (U x) (Q x) (hchar x)).1.trans (congrArg (elementResidueDegree F) (hU x))
  have he (x : T) : (p x).val.e = 1 := by
    have h := (hinv (U x) (Q x) (hchar x)).2
    rw [hU x, (D x).ramificationIndex] at h
    exact mul_left_cancel₀ (Nat.ne_of_gt L.period_pos) (h.trans (mul_one _).symm)
  let I (a : Set.range p) := {x : T // p x = a.val}
  have polynomialMaps (a : Set.range p) : ∃ φ : I a → FieldPolynomial qF,
      (∀ x, ((φ x).exponent : ℕ) = a.val.val.d ∧
        (φ x).poly ∈ irreduciblePolynomialLabels (a.val.val.f (N / L.period))
          (polarExtensionField (labelFieldSize qF) (φ x).exponent)) ∧
      (∀ x y, φ x = φ y →
        AreConjugatePairs x.val.val.2.representation y.val.val.2.representation) := by
    obtain ⟨x₀, hx₀⟩ := a.property
    let i₀ : I a := ⟨x₀, hx₀⟩
    have hd₀ : a.val.val.d = elementResidueDegree F (D x₀).stratum.b := hx₀ ▸ hd x₀
    refine exists_polynomialLabelsOnFiber (fun z : I a => z.val.val) (fun z => D z.val)
      hN' i₀ a.val.val hd₀ (fun z => hσ (Q z.val) (Q x₀) ?_)
    apply Subtype.ext
    exact congrArg (fun w : B => w.val) (z.property.trans hx₀.symm)
  choose φ hφ hfiber using polynomialMaps
  let Z := Σ a : Set.range p, I a
  let assemble (s : Z) : extendedLabelSet m L.period (N / L.period) qF :=
    ⟨(s.1.val.val, φ s.1 s.2), s.1.val.property, (hφ s.1 s.2).1, (hφ s.1 s.2).2⟩
  have assembledFiber (v w : Z) (h : assemble v = assemble w) :
      AreConjugatePairs v.2.val.val.2.representation w.2.val.val.2.representation := by
    obtain ⟨a, x⟩ := v
    obtain ⟨b, y⟩ := w
    have hab : a = b := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z => z.val.1) h
    subst b
    exact hfiber a x y (congrArg (fun z => z.val.2) h)
  let embed (x : T) : Z := ⟨⟨p x, ⟨x, rfl⟩⟩, ⟨x, rfl⟩⟩
  rw [← ht]
  exact ⟨fun x => assemble (embed x), he, fun x y h => assembledFiber (embed x) (embed y) h⟩

end OnPrincipalOrder

end Langlands.BushnellKutzko
