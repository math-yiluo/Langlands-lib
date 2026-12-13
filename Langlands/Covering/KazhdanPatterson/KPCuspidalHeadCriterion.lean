import Langlands.Covering.KazhdanPatterson.KPCuspidalHeadCriterionStatement
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrable
import Langlands.Group.GL.RankReindex

/-! # Character orders and cuspidality of lifts of linear segment heads -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- A scalar character is determined by its action on any nonzero vector. -/
theorem eq_of_hasScalarCharacter {C G : Type*} [Group C] [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    {z : C →* G} {ω ω' : C →* ℂˣ} (hi : π.IsIrreducible)
    (hω : HasScalarCharacter π z ω) (hω' : HasScalarCharacter π z ω') : ω = ω' := by
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact MonoidHom.ext fun c => Units.ext (smul_left_injective ℂ hv
    ((hω c v).symm.trans (hω' c v)))

/-- The order on the roots of unity divides precisely the exponents giving the trivial power. -/
theorem scalarOrder_dvd_iff {F : Type*} [Field F] (n : ℕ) (ω : Fˣ →* ℂˣ) (m : ℕ) :
    orderOf (ω.comp (rootsOfUnity n F).subtype) ∣ m ↔ ∀ ζ : rootsOfUnity n F, ω ζ ^ m = 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h ζ
    simpa using DFunLike.congr_fun h ζ
  · intro h
    exact MonoidHom.ext fun ζ => by simpa using h ζ

/-- A proper nonzero cut is possible precisely when the order is a proper divisor of the
length, provided that it divides the length. -/
theorem exists_scalarOrder_cut_iff {F : Type*} [Field F] (n : ℕ) (ω : Fˣ →* ℂˣ)
    {R m : ℕ} (hR : 0 < R) (hm : 0 < m)
    (hd : orderOf (ω.comp (rootsOfUnity n F).subtype) ∣ m) :
    (∃ l : ℕ, 0 < l ∧ l < m * R ∧ R ∣ l ∧ ∀ ζ : rootsOfUnity n F, ω ζ ^ (l / R) = 1) ↔
      orderOf (ω.comp (rootsOfUnity n F).subtype) ≠ m := by
  let s := orderOf (ω.comp (rootsOfUnity n F).subtype)
  constructor
  · rintro ⟨l, hl, hlt, hdiv, hpow⟩ heq
    have hdl : m ∣ l / R := heq ▸ (scalarOrder_dvd_iff n ω _).mpr hpow
    have he := Nat.div_mul_cancel hdiv
    have hp : 0 < l / R := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at he; omega
    have := Nat.mul_le_mul_right R (Nat.le_of_dvd hp hdl)
    omega
  · intro hne
    have hs : 0 < s := Nat.pos_of_ne_zero fun h => by
      change s ∣ m at hd
      rw [h, zero_dvd_iff] at hd
      omega
    have hlt : s < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd) hne
    refine ⟨s * R, Nat.mul_pos hs hR, Nat.mul_lt_mul_of_pos_right hlt hR, dvd_mul_left _ _, ?_⟩
    rw [Nat.mul_div_cancel _ hR, ← scalarOrder_dvd_iff]

/-- The two cuspidality implications follow from the maximal Jacquet and scalar character
formulas for lifts of segment heads. -/
theorem kpCuspidalHeadCriterion : KPCuspidalHeadCriterionStatement := by
  intro hJ hGL F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T Sq
    Δ A hrep ωρ hωρ π hπ ω hω htriv s
  let := (D Δ.degree).topology
  let := (D Δ.degree).isTopologicalGroup
  have hdiv : s ∣ Δ.length := by
    obtain ⟨ω', hω', hpow⟩ := (hGL F).2.2.1 Δ A hrep ωρ hωρ π hπ
    have hi : π.representation.IsIrreducible := by
      obtain ⟨_, _, h⟩ := hπ
      exact h.1
    have he := eq_of_hasScalarCharacter hi hω' hω
    apply (scalarOrder_dvd_iff n ωρ Δ.length).mpr
    intro ζ
    rw [← hpow n (NeZero.pos n) ζ, he, htriv]
  have hcut := exists_scalarOrder_cut_iff n ωρ Δ.rank_pos Δ.length_pos hdiv
  have hj := hJ F n hζ hn hA H hH c hc ψ hψ D ε Δ A hrep ωρ hωρ π hπ ω hω htriv Δ.degree rfl
  rw [GeneralLinear.reindex_finCongr_rfl] at hj
  constructor
  · intro L hi hq hlift
    have ha : IsAdmissible L.obj.representation := hlift.2.2.2.choose
    have hsq := essentiallySquareIntegrableModuloCenter_of_isKPQuasicuspidal
      _ _ hn ε Δ.degree_pos L hi ha hq
    have hjL := (hj L hi hsq hlift).1
    by_contra hne
    obtain ⟨l, hl, hlt, hd, hpow⟩ := hcut.mpr hne
    have hnz := (hjL l hl hlt).mpr ⟨hd, hpow⟩
    exact (not_nontrivial_iff_subsingleton.mpr
      (subsingleton_kpNormalizedJacquet_of_isKPQuasicuspidal _ _ hn ε L hq _
        (parabolic_ofPair_ne_top F hl (Nat.sub_pos_of_lt hlt) (Nat.add_sub_cancel' hlt.le)))) hnz
  · intro hs L hsq hlift
    have hjL := (hj L hsq.1 hsq.2 hlift).1
    apply isKPQuasicuspidal_of_subsingleton_ofPair _ _ hn ε L
    intro l hl hlt
    apply not_nontrivial_iff_subsingleton.mp
    intro hnz
    exact hcut.mp ⟨l, hl, hlt, (hjL l hl hlt).mp hnz⟩ hs

end Langlands.KazhdanPatterson
