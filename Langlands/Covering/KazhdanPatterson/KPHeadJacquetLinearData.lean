import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement
import Langlands.AllFieldBZ.Representation.CuspidalSupport.UniformJacquetVanishingProof

/-! # Linear segment data for Jacquet transfer -/

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.KazhdanPatterson.HeadJacquet

open GeneralLinear (BlockShape)
open Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
open Langlands.Classification (HasScalarCharacter)
open Langlands.Classification.SegmentSocleJacquetReduction (nontrivial_of_isIrreducible)
open scoped NNReal

/-- An ordered cut of `Δ` for the upper Jacquet module of a head.
The first segment is the high end and the second is the initial piece. -/
def IsOrderedCut {F : AllFieldBZ.LocalFieldPackage.{0}} {T : F.TopologicalData}
    (Δ Γ₁ Γ₂ : Segment.{0,0} T) : Prop :=
  Γ₂.base = Δ.base ∧ Γ₁.base = Δ.base.twist (Γ₂.length : ℝ) ∧
    Γ₁.length + Γ₂.length = Δ.length

section Support

variable {F : AllFieldBZ.LocalFieldPackage.{0}} (T : F.TopologicalData)

/-- The supercuspidal support of an equivalent copy of a segment head, allowing a
change of the natural number indexing the group. -/
theorem support_head (Δ : Segment.{0,0} T) (r : ℕ) (h : Δ.degree = r)
    (π σ : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear r F.Carrier))
    (hp : T.IsSegmentHead Δ (h.symm ▸ π)) :
    letI := T.topology
    σ.IsIrreducible → Nonempty (π.representation.Equiv σ.representation) →
    T.IsSupercuspidalSupport σ (List.ofFn fun i : Fin Δ.length => Δ.member i) := by
  subst r
  let := T.topology
  intro hi he
  obtain ⟨e⟩ := he
  obtain ⟨A, hA, _, q, hq, -⟩ := hp
  refine ⟨Δ.length, fun i => Δ.member i, rfl, by simp [Segment.member, Nat.mul_comm],
    T.segmentFactor Δ A, T.segmentFactor_isRepresentedBy Δ hA, hi, ?_⟩
  exact SmoothRep.IsQuotient.isSubquotient
    ⟨SmoothRep.ofHom (e.toIntertwiningMap.comp q), e.surjective.comp hq⟩

/-- Equivalent heads have the same segment, including when both are given at a
common transported rank. -/
theorem segment_eq (Δ Γ : Segment.{0,0} T) (r : ℕ) (h : Δ.degree = r) (k : Γ.degree = r)
    (π σ : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear r F.Carrier))
    (hp : T.IsSegmentHead Δ (h.symm ▸ π)) (hs : T.IsSegmentHead Γ (k.symm ▸ σ)) :
    letI := T.topology
    Nonempty (π.representation.Equiv σ.representation) → Δ = Γ := by
  let := T.topology
  intro he
  subst r
  have hi := hp.choose_spec.2.1
  have p := support_head T Γ _ k σ π hs hi (he.map fun e => e.symm)
  have q := support_head T Δ _ rfl π π hp hi ⟨.refl _⟩
  have eq := AllFieldBZ.glSupercuspidalSupportUniqueness F T _ Δ.degree_pos π hi _ _ q p
  apply Segment.eq_of_support_eq (AllFieldBZ.Classification.cuspidalIntegralTwistFreeness T)
  ext ρ
  have mem (D : Segment.{0,0} T) : ρ ∈ D.support ↔
      ρ ∈ (List.ofFn (fun i : Fin D.length => D.member i) : Multiset _) := by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i, i.isLt, he⟩⟩
  rw [mem Δ, mem Γ, eq]

/-- A nondivisible block forces the normalized linear Jacquet module to vanish. -/
theorem zero_of_not_dvd (Δ : Segment.{0,0} T)
    (π : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hp : T.IsSegmentHead Δ π) (B : BlockShape Δ.degree) (i : Fin B.length)
    (hd : ¬ Δ.rank ∣ B.size i) :
    letI := T.topology
    Subsingleton ((T.normalizedJacquetFunctor B).obj π) := by
  let := T.topology
  obtain ⟨A, _, _, q, hq, -⟩ := hp
  let C := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let factors := T.segmentFactor Δ A
  let σ := FiniteTensor.externalSmoothObject (fun i => (factors i).obj)
  have hσ := (AllFieldBZ.CuspidalSupport.glCuspidalTensor.{0,0}
      F T Δ.degree Δ.degree_pos C factors).2.2
  have hsub : SmoothRep.IsSubquotient π (T.segmentInduced Δ A) :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩
  exact AllFieldBZ.CuspidalSupport.uniformJacquetVanishing.{0,0} F T
    Δ.degree Δ.rank C B (fun _ => rfl) i hd σ hσ π hsub

end Support

section Scalars

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "T₀" => (id (α := AllFieldBZ.LocalFieldPackage.TopologicalData (AllFieldBZ.LocalFieldPackage.ofField F)) (LocalFieldData.ofInstances F))

private theorem power_scalar (r n : ℕ) (s : ℝ) (hn : 0 < n) (ζ : rootsOfUnity n F) :
    (T₀).determinantPowerCharacter r s (GeneralLinear.scalar (ζ : Fˣ)) = 1 := by
  have hz : (ζ : Fˣ) ^ n = 1 := ζ.property
  have ht : (T₀).normalizedAbsUnits (ζ : Fˣ) = 1 := by
    apply Units.ext
    apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
    erw [← Units.val_pow_eq_pow_val, ← map_pow, hz, map_one, Units.val_one, one_pow]
  apply Units.ext
  rw [coe_realPowerCharacter, (T₀).determinantNorm_scalar, ht, one_pow]
  simp

/-- The order of the scalar character on roots of unity is unchanged by moving the
initial supercuspidal representation along the twist line. The power contributed by
a head then depends only on its length. -/
theorem factor_scalars (hSQ : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (Δ : Segment.{0,0} T₀)
    (A : GeneralLinear.SupercuspidalRep.{0,0} (F := F) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A) (ωρ : Fˣ →* ℂˣ)
    (hωρ : HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ)
    (Γ : Segment.{0,0} T₀) (j r : ℕ) (hb : Γ.base = Δ.member j) (h : Γ.degree = r)
    (σ : SmoothRep.{0,0,0} ℂ (GeneralLinear r F))
    (hs : (T₀).IsSegmentHead Γ (h.symm ▸ σ)) :
    ∃ χ : Fˣ →* ℂˣ, (σ.representation.IsIrreducible ∧
      JacquetLanglands.IsEssentiallySquareIntegrable σ.representation ∧
      HasScalarCharacter σ.representation GeneralLinear.scalar χ) ∧
      ∀ (n : ℕ), 0 < n → ∀ ζ : rootsOfUnity n F, χ ζ = ωρ ζ ^ Γ.length := by
  subst r
  obtain ⟨b, m, hm⟩ := Γ
  change b = Δ.member j at hb
  subst b
  let Γ : Segment.{0,0} T₀ := ⟨Δ.member j, m, hm⟩
  let A' := AllFieldBZ.Classification.SegmentFullJacquet.twistedFactor T₀ A (j : ℝ)
  have hA' : Γ.base.IsRepresentedBy A' :=
    congrArg ((T₀).supercuspidalClassRealPowerTwist Δ.rank (j : ℝ)) hA
  obtain ⟨χ, hχ, hval⟩ := (hSQ F).2.2.1 Γ A' hA' _
    (Langlands.Classification.hasScalarCharacter_twist
      ((T₀).determinantPowerCharacter Δ.rank (j : ℝ)) hωρ) σ hs
  refine ⟨χ, ⟨hs.choose_spec.2.1, (hSQ F).2.1 Γ σ hs, hχ⟩, ?_⟩
  intro n hn ζ
  erw [hval n hn ζ, MonoidHom.mul_apply, MonoidHom.comp_apply,
    power_scalar _ _ _ hn ζ, mul_one]

/-- A supplied trivial restriction for the whole head forces the full-length
power of the base character to be trivial. -/
theorem whole_power (hSQ : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (Δ : Segment.{0,0} T₀)
    (A : GeneralLinear.SupercuspidalRep.{0,0} (F := F) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A) (ωρ : Fˣ →* ℂˣ)
    (hωρ : HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)) (hp : (T₀).IsSegmentHead Δ π)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π.representation GeneralLinear.scalar ω)
    (n : ℕ) (hn : 0 < n) (htriv : ∀ ζ : rootsOfUnity n F, ω ζ = 1) :
    ∀ ζ : rootsOfUnity n F, ωρ ζ ^ Δ.length = 1 := by
  obtain ⟨χ, hχ, hval⟩ := (hSQ F).2.2.1 Δ A hA ωρ hωρ π hp
  have := nontrivial_of_isIrreducible π.representation hp.choose_spec.2.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  intro ζ
  have he : χ ζ = ω ζ := Units.ext (smul_left_injective ℂ hx
    ((hχ ζ x).symm.trans (hω ζ x)))
  exact (hval n hn ζ).symm.trans (he.trans (htriv ζ))

/-- The two linear factors at a divisible cut, with their ordered segment data
and the powers giving their scalar characters on roots of unity. -/
theorem pair_factors (hSQ : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (Δ : Segment.{0,0} T₀)
    (A : GeneralLinear.SupercuspidalRep.{0,0} (F := F) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A) (ωρ : Fˣ →* ℂˣ)
    (hωρ : HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)) (hp : (T₀).IsSegmentHead Δ π)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a + b = Δ.degree) (hd : Δ.rank ∣ a) :
    let B := BlockShape.ofPair a b ha hb h
    letI := (T₀).topology
    ∃ (Γ : Fin 2 → Segment.{0,0} T₀) (hΓ : ∀ i, (Γ i).degree = B.size i)
      (τ : ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) F)) (χ : Fin 2 → Fˣ →* ℂˣ),
      Nonempty ((((T₀).normalizedJacquetFunctor B).obj π).representation.Equiv
        (FiniteTensor.externalSmoothObject τ).representation) ∧
      (∀ i, (τ i).representation.IsIrreducible ∧
        JacquetLanglands.IsEssentiallySquareIntegrable (τ i).representation ∧
        HasScalarCharacter (τ i).representation GeneralLinear.scalar (χ i)) ∧
      (∀ i, (T₀).IsSegmentHead (Γ i) ((hΓ i).symm ▸ τ i)) ∧
      (∀ i n, 0 < n → ∀ ζ : rootsOfUnity n F, χ i ζ = ωρ ζ ^ (Γ i).length) ∧
      (Γ 0).length = a / Δ.rank ∧ IsOrderedCut Δ (Γ 0) (Γ 1) := by
  let B := BlockShape.ofPair a b ha hb h
  have hd' : Δ.rank ∣ b := (Nat.dvd_add_right hd).mp (h.symm ▸ dvd_mul_left _ _)
  have hadd : a / Δ.rank + b / Δ.rank = Δ.length := by
    apply Nat.eq_of_mul_eq_mul_right Δ.rank_pos
    rw [add_mul, Nat.div_mul_cancel hd, Nat.div_mul_cancel hd']
    exact h
  have hdiv : ∀ i : Fin B.length, Δ.rank ∣ B.size i := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hd
    · exact hd'
  obtain ⟨Γ, hΓ, τ, hcut, he⟩ :=
    (AllFieldBZ.Classification.divisibleBlockSegmentJacquet _ T₀ Δ π B hdiv).2 hp
  choose χ hχ using fun i => factor_scalars hSQ Δ A hA ωρ hωρ (Γ i) _ _
    (hcut i).2.1 (hΓ i) (τ i) (hcut i).2.2
  have l0 : (Γ (0 : Fin 2)).length = a / Δ.rank := (hcut (0 : Fin 2)).1
  have l1 : (Γ (1 : Fin 2)).length = b / Δ.rank := (hcut (1 : Fin 2)).1
  refine ⟨Γ, hΓ, τ, χ, he, fun i => (hχ i).1, fun i => (hcut i).2.2,
    fun i => (hχ i).2, l0, ?_, ?_, by rw [l0, l1, hadd]⟩
  · have key := (hcut (1 : Fin 2)).2.1
    have e : (∑ j : Fin 2 with j < 1, B.size j / Δ.rank) = a / Δ.rank := by
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp only [Fin.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero]
      rfl
    refine key.trans ((congrArg Δ.member ?_).trans Δ.member_zero)
    change Δ.length - (∑ j : Fin 2 with j < 1, B.size j / Δ.rank) - b / Δ.rank = 0
    rw [e]
    omega
  · have key := (hcut (0 : Fin 2)).2.1
    have e : (∑ j : Fin 2 with j < 0, B.size j / Δ.rank) = 0 := by simp
    refine key.trans (congrArg Δ.member (show
      Δ.length - (∑ j : Fin 2 with j < 0, B.size j / Δ.rank) - a / Δ.rank =
        (Γ (1 : Fin 2)).length from ?_))
    rw [e]
    omega

end Scalars

end Langlands.KazhdanPatterson.HeadJacquet
