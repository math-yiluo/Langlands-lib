import Langlands.BaseChange.CyclicInductionFieldUnitMatching
import Langlands.BaseChange.CyclicInductionCompositeUnitMatching
import Langlands.BaseChange.CyclicInductionCompositeIntegralConjugator
import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

/-! # Composite unit matching for unramified cyclic induction from the fundamental lemma -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Correspondence Langlands.Unramified

universe u v w

section Integers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An element of a nonarchimedean local field is integral exactly when its residue-normalized
absolute value is at most one. -/
theorem mem_integer_iff_residueNormalizedAbsoluteValue_le_one (x : F) :
    x ∈ (ValuativeRel.valuation F).integer ↔
      LocalField.residueNormalizedAbsoluteValue F x ≤ 1 := by
  refine ⟨residueNormalizedAbsoluteValue_le_one_of_mem_integer, fun h => ?_⟩
  have hv : x ≤ᵥ 1 := LocalField.vle_of_residueNormalizedAbsoluteValue_le F (by simpa using h)
  exact (Valuation.mem_integer_iff _ x).mpr (by
    simpa using (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) x 1).mp hv)

end Integers

section Coordinates

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {E' : Type w} [Field E'] [Algebra F E']

/-- A character of `F^×` whose kernel is the norm group of `E'` is trivial on every norm. -/
theorem map_eq_one_of_ker_eq_normSubgroup [FiniteDimensional F E'] (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E') (a : Fˣ)
    (ha : ∃ y : E', Algebra.norm F y = a) : κ a = 1 := by
  obtain ⟨y, hy⟩ := ha
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hy
    exact a.ne_zero hy.symm
  rw [← MonoidHom.mem_ker, hκ]
  exact ⟨Units.mk0 y hy0, Units.ext hy⟩

/-- If `σ x = ε x` and the coordinates of `ε` all equal `ε'`, then
`τ(c(x)_0) = ε'^(p+1) c(x)_0`. The proof iterates the shift to obtain
`c(x)_k = ε'^k c(x)_0` and uses the wrap equation at the last coordinate. -/
theorem compositeCoordinate_wrap {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} {p : ℕ}
    (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) (ε x : E) (ε' : E')
    (hε : ∀ k, c ε k = ε') (hx : σ x = ε * x) :
    τ (c x 0) = ε' ^ (p + 1) * c x 0 := by
  have hσk : ∀ k, c (σ x) k = ε' * c x k := by
    intro k
    rw [hx, map_mul, Pi.mul_apply, hε]
  have hpow : ∀ (k : ℕ) (hk : k < p + 1), c x ⟨k, hk⟩ = ε' ^ k * c x 0 := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, one_mul]; rfl
    | succ k ih =>
      intro hk
      have h := hshift x ⟨k, by omega⟩
      rw [hσk] at h
      have h' : c x ⟨k + 1, hk⟩ = ε' * c x ⟨k, by omega⟩ := h.symm
      rw [h', ih (by omega), pow_succ', mul_assoc]
  rw [← hwrap, hσk, show (Fin.last p) = ⟨p, by omega⟩ from rfl, hpow p (by omega), ← mul_assoc,
    ← pow_succ']

/-- The sign of the eigenvector condition descends to the coordinate field: if
`σ e₀ = (-1)^(m((p+1)q-1)) e₀`, then `τ(c(e₀)_0) = (-1)^(m(p+1)(q-1)) c(e₀)_0`. -/
theorem compositeCoordinate_eigen {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} {m p q : ℕ} (hq : 0 < q)
    (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) (e₀ : E)
    (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀) :
    τ (c e₀ 0) = (-1) ^ (m * (p + 1) * (q - 1)) * c e₀ 0 := by
  have hε : ∀ k, c ((-1) ^ (m * ((p + 1) * q - 1))) k = (-1 : E') ^ (m * ((p + 1) * q - 1)) := by
    intro k
    rw [map_pow, map_neg, map_one]
    rfl
  rw [compositeCoordinate_wrap c hshift hwrap _ e₀ _ hε hEig, ← pow_mul]
  congr 1
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self p
  have h1 : (p + 1) * (q' + 1) - 1 = (p + 1) * q' + p := by
    rw [Nat.mul_succ]
    omega
  have h2 : m * ((p + 1) * (q' + 1) - 1) * (p + 1) =
      m * (p + 1) * (q' + 1 - 1) + m * (q' + 1) * (t + t) := by
    rw [h1, ← ht, Nat.add_sub_cancel]
    ring
  rw [h2, pow_add, Even.neg_one_pow (Even.mul_left (show Even (t + t) from ⟨t, rfl⟩) (m * (q' + 1))), mul_one]

end Coordinates

section Sets

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {E' : Type w} [Field E'] [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [Algebra F E'] {m p : ℕ} (hm : 0 < m)

/-- If a subring `O_E` of `E` consists of the elements all of whose coordinates are integral,
the points of `GL_m(E)` whose block coordinates are integral are `GL_m(O_E)`. -/
theorem compositeBlockEquiv_preimage_leviIntegralCompacts (c : E ≃ₐ[F] (Fin p → E'))
    (OE : Subring E)
    (hOE : ∀ y : E, y ∈ OE ↔ ∀ k, c y k ∈ (ValuativeRel.valuation E').integer) :
    compositeBlockEquiv hm c ⁻¹'
        (leviIntegralCompacts E' (cyclicInductionSplitBlockShape m p hm) :
          Set ((cyclicInductionSplitBlockShape m p hm).Levi E')) =
      (GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)) := by
  ext γ
  simp only [Set.mem_preimage, coe_leviIntegralCompacts, Set.mem_ofPred_eq, SetLike.mem_coe,
    GeneralLinearGroup.mem_integralSubgroup, hOE]
  have hinv : ∀ k, (compositeBlockEquiv hm c γ k)⁻¹ = compositeBlockEquiv hm c γ⁻¹ k := by
    intro k
    rw [map_inv, Pi.inv_apply]
  constructor
  · intro h
    refine ⟨fun a b k => ?_, fun a b k => ?_⟩
    · have := (h k).1 a b
      rwa [compositeBlockEquiv_apply_apply] at this
    · have := (h k).2 a b
      rwa [hinv, compositeBlockEquiv_apply_apply] at this
  · rintro ⟨h1, h2⟩ k
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [compositeBlockEquiv_apply_apply]
      exact h1 a b k
    · rw [hinv, compositeBlockEquiv_apply_apply]
      exact h2 a b k

end Sets

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {ℓ : ℕ} [Fact ℓ.Prime]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- **Composite unit matching from the fundamental lemma.** Let `Q/P` be an unramified cyclic
extension of degree `q` of finite extensions of `ℚ_ℓ` with generator `τ`, and `E` a cyclic
`P`-algebra of degree `(p+1)q` with generator `σ` and coordinates `c : E ≅ Q^(p+1)` in which
`σ` shifts the factors and acts by `τ` on the last one. Let `O_E ⊆ E` be the elements with
integral coordinates, `b` a `P`-basis of `E` and `b'` a `P`-basis of `Q` that are integral,
`κ` a character of `P^×` with kernel the norm group of `Q`, `e₀ ∈ E` with
`σ e₀ = (-1)^(m((p+1)q-1)) e₀` and `c(e₀)_0` a unit, and `m(p+1)q < ℓ`. The fundamental lemma
implies that the characteristic functions of `GL_{m(p+1)q}(𝒪_P)` and `GL_m(O_E)` match. -/
theorem areWeightedTransferMatching_padicCompositeUnit
    (hFL : CyclicInductionFundamentalLemmaStatement.{u, v})
    (P : PadicField.{u} ℓ) (Q : PadicField.{v} ℓ)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic ℓ) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier] [IsModuleTopology P.Carrier Q.Carrier]
    {E : Type w} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra P.Carrier E]
    {m p q : ℕ} (hm : 0 < m)
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (σ : E ≃ₐ[P.Carrier] E) (τ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier)
    (hσ : IsCyclicAlgebra σ ((p + 1) * q)) (hτ : IsCyclicAlgebra τ q)
    (hram : Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex)
    (hℓ : m * (p + 1) * q < ℓ)
    (c : E ≃ₐ[P.Carrier] (Fin (p + 1) → Q.Carrier)) (hc : Continuous c) (hi : Continuous c.symm)
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (OE : Subring E)
    (hOE : ∀ y : E, y ∈ OE ↔
      ∀ k, LocalField.residueNormalizedAbsoluteValue Q.Carrier (c y k) ≤ 1)
    (b : Module.Basis (Fin ((p + 1) * q)) P.Carrier E)
    (hb : ∀ y : E, y ∈ OE ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b.repr y i) ≤ 1)
    (b' : Module.Basis (Fin q) P.Carrier Q.Carrier)
    (hb' : ∀ z : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier z ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b'.repr z i) ≤ 1)
    (κ : P.Carrierˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier)
    (e₀ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀)
    (he₀ : LocalField.residueNormalizedAbsoluteValue Q.Carrier (c e₀ 0) = 1)
    (μG : Measure (GeneralLinear (m * ((p + 1) * q)) P.Carrier)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact P.Carrier (m * ((p + 1) * q)) :
      Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)) = 1)
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (hμH : μH (GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)) = 1) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m)
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor
        (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom b κ σ e₀) μG μH
      ((standardMaximalCompact P.Carrier (m * ((p + 1) * q)) :
        Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)).indicator 1)
      ((GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)).indicator 1) := by
  have hOE' : ∀ y : E, y ∈ OE ↔ ∀ k, c y k ∈ (ValuativeRel.valuation Q.Carrier).integer := by
    intro y
    simp only [hOE y, mem_integer_iff_residueNormalizedAbsoluteValue_le_one]
  have hset := compositeBlockEquiv_preimage_leviIntegralCompacts hm c OE hOE'
  obtain ⟨x, hxK, hx⟩ := exists_integral_conj_algebraRestrictionEmbedding_composite hm
    (ValuativeRel.valuation P.Carrier).integer (ValuativeRel.valuation Q.Carrier).integer c b b'
    (Nat.mul_assoc m (p + 1) q)
    (fun y => by simp only [mem_integer_iff_residueNormalizedAbsoluteValue_le_one, ← hb, hOE'])
    (fun z => by simp only [mem_integer_iff_residueNormalizedAbsoluteValue_le_one, hb'])
  have hq : 0 < q := Module.finrank_pos.trans_eq hτ.2.1
  have hEig' := compositeCoordinate_eigen hq c hshift hwrap e₀ hEig
  have hFL' : ∀ (μG' : Measure (GeneralLinear (m * (p + 1) * q) P.Carrier))
      (μH' : Measure (GeneralLinear (m * (p + 1)) Q.Carrier)), μG'.IsHaarMeasure →
      μH'.IsHaarMeasure →
      μG' (standardMaximalCompact P.Carrier (m * (p + 1) * q)) = 1 →
      μH' (standardMaximalCompact Q.Carrier (m * (p + 1))) = 1 →
      AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1)))
        (κ.comp GeneralLinear.determinant)
        (algebraInductionTransferFactor
          (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom b' κ τ (c e₀ 0))
        μG' μH'
        ((standardMaximalCompact P.Carrier (m * (p + 1) * q) :
          Set (GeneralLinear (m * (p + 1) * q) P.Carrier)).indicator 1)
        ((standardMaximalCompact Q.Carrier (m * (p + 1)) :
          Set (GeneralLinear (m * (p + 1)) Q.Carrier)).indicator 1) :=
    fun μG' μH' _ _ h1 h2 => areWeightedTransferMatching_unit_of_fundamentalLemma hFL P Q τ
      (Nat.mul_pos hm p.succ_pos) hτ hram hℓ κ hκ b' hb' (c e₀ 0) he₀ hEig' μG' μH' h1 h2
  rw [← hset] at hμH ⊢
  exact areWeightedTransferMatching_compositeUnit hm hσ hτ c hc hi hshift hwrap b b' κ
    (map_eq_one_of_ker_eq_normSubgroup κ hκ) e₀ hEig x hxK hx hFL' μG hμG μH hμH

set_option backward.isDefEq.respectTransparency false in
/-- Composite unit matching for unramified cyclic induction from the fundamental lemma
(Henniart–Herb §7.8). Assume `CyclicInductionFundamentalLemmaStatement`. Let `Q/P` be an
unramified cyclic extension of degree `q` of finite extensions of `ℚ_ℓ` with generator `τ`, `E` a
topological `P`-algebra, cyclic of degree `(p+1)q` with generator `σ`, and
`c : E ≅ Q^(p+1)` an isomorphism of `P`-algebras and of topological spaces with
`c(σ x)_j = c(x)_{j+1}` for `j < p` and `c(σ x)_p = τ(c(x)_0)`. Let `O_E ⊆ E` be the subring of
elements whose coordinates are integral, `b` a `P`-basis of `E` and `b'` a `P`-basis of `Q`
characterizing `O_E` and `𝒪_Q` by integral coordinates, `κ` a character of `P^×` with kernel the
norm group of `Q`, and `e₀ ∈ E` with `σ e₀ = (-1)^{m((p+1)q-1)} e₀` and `c(e₀)_0` a unit. If
`m > 0` and `m(p+1)q < ℓ`, then for all Haar measures on `GL_{m(p+1)q}(P)` and `GL_m(E)` giving
`GL_{m(p+1)q}(𝒪_P)` and `GL_m(O_E)` volume one, the characteristic functions of these subgroups
match for the restriction embedding along `b`, the weight `κ ∘ det` and the cyclic induction
transfer factor `algebraInductionTransferFactor` of `b`, `κ`, `σ`, `e₀`. -/
def CyclicInductionPadicCompositeUnitMatchingStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, v} →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (P : PadicField.{u} ℓ) (Q : PadicField.{v} ℓ)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic ℓ) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier] [IsModuleTopology P.Carrier Q.Carrier]
    (E : Type w) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra P.Carrier E]
    (m p q : ℕ), 0 < m →
    ∀ [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (σ : E ≃ₐ[P.Carrier] E) (τ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier),
    IsCyclicAlgebra σ ((p + 1) * q) → IsCyclicAlgebra τ q →
    Q.canonicalTopologicalData.ramificationIndex =
      P.canonicalTopologicalData.ramificationIndex →
    m * (p + 1) * q < ℓ →
    ∀ c : E ≃ₐ[P.Carrier] (Fin (p + 1) → Q.Carrier), Continuous c → Continuous c.symm →
    (∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ OE : Subring E, (∀ y : E, y ∈ OE ↔
      ∀ k, LocalField.residueNormalizedAbsoluteValue Q.Carrier (c y k) ≤ 1) →
    ∀ b : Module.Basis (Fin ((p + 1) * q)) P.Carrier E, (∀ y : E, y ∈ OE ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b.repr y i) ≤ 1) →
    ∀ b' : Module.Basis (Fin q) P.Carrier Q.Carrier,
      (∀ z : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier z ≤ 1 ↔
        ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b'.repr z i) ≤ 1) →
    ∀ κ : P.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier →
    ∀ e₀ : E, σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
      LocalField.residueNormalizedAbsoluteValue Q.Carrier (c e₀ 0) = 1 →
    ∀ (μG : Measure (GeneralLinear (m * ((p + 1) * q)) P.Carrier))
      (μH : Measure (GeneralLinear m E)), μG.IsHaarMeasure → μH.IsHaarMeasure →
      μG (standardMaximalCompact P.Carrier (m * ((p + 1) * q)) :
        Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)) = 1 →
      μH (GeneralLinearGroup.integralSubgroup (Fin m) OE : Set (GeneralLinear m E)) = 1 →
      AreWeightedTransferMatching (algebraRestrictionEmbedding b m)
        (κ.comp GeneralLinear.determinant)
        (algebraInductionTransferFactor
          (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom b κ σ e₀) μG μH
        ((standardMaximalCompact P.Carrier (m * ((p + 1) * q)) :
          Set (GeneralLinear (m * ((p + 1) * q)) P.Carrier)).indicator 1)
        ((GeneralLinearGroup.integralSubgroup (Fin m) OE :
          Set (GeneralLinear m E)).indicator 1)

/-- Proof of `CyclicInductionPadicCompositeUnitMatchingStatement` by
`areWeightedTransferMatching_padicCompositeUnit`. -/
theorem cyclicInductionPadicCompositeUnitMatching :
    CyclicInductionPadicCompositeUnitMatchingStatement.{u, v, w} := by
  intro hFL ℓ _ P Q _ _ _ _ E _ _ _ _ m p q hm _ _ σ τ hσ hτ hram hℓ c hc hi hshift hwrap OE hOE
    b hb b' hb' κ hκ e₀ hEig he₀ μG μH _ _ hμG hμH
  exact areWeightedTransferMatching_padicCompositeUnit hFL P Q hm σ τ hσ hτ hram hℓ c hc hi
    hshift hwrap OE hOE b hb b' hb' κ hκ e₀ hEig he₀ μG hμG μH hμH

end Padic

end Langlands.BaseChange
