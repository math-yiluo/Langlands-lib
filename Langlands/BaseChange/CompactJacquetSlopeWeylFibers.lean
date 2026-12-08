import Langlands.BaseChange.CompactJacquetSlopePartition

/-! # Multiplicity of the Weyl map on an ordered slope chamber -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open GeneralLinear Jacquet JacquetLanglands QuotientIntegration Set

universe u

variable {F : Type u} [Field F] {n : ℕ} (T : WeylTorus F n) (B : BlockShape n)

/-- The elements of the block Levi normalizing the rational torus. -/
def leviNormalizer : Subgroup (GeneralLinear n F) :=
  Subgroup.normalizer (T.val : Set (GeneralLinear n F)) ⊓ B.leviSubgroup F

/-- The rational normalizer in the block Levi modulo the torus. -/
abbrev LeviRationalWeylGroup :=
  T.leviNormalizer B ⧸ T.val.subgroupOf (T.leviNormalizer B)

/-- Taking ambient normalizer cosets embeds the Levi Weyl group into the ambient
Weyl group. -/
def leviRationalWeylEmbedding : T.LeviRationalWeylGroup B ↪ T.RationalWeylGroup where
  toFun := Quotient.map (Subgroup.inclusion inf_le_left) fun a b h => by
    have hab := (QuotientGroup.leftRel_apply (s := T.val.subgroupOf (T.leviNormalizer B))
      (x := a) (y := b)).mp h
    exact QuotientGroup.leftRel_apply.mpr hab
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro he
        let N := Subgroup.normalizer (T.val : Set (GeneralLinear n F))
        let j : T.leviNormalizer B →* N := Subgroup.inclusion inf_le_left
        change (Quotient.mk _ (j a) : T.RationalWeylGroup) = Quotient.mk _ (j b) at he
        have hab := (QuotientGroup.leftRel_apply (s := T.val.subgroupOf N)
          (x := j a) (y := j b)).mp (Quotient.exact he)
        apply Quotient.sound
        exact (QuotientGroup.leftRel_apply (s := T.val.subgroupOf (T.leviNormalizer B))
          (x := a) (y := b)).mpr hab

theorem natCard_leviRationalWeylGroup_pos : 0 < Nat.card (T.LeviRationalWeylGroup B) := by
  let _ := T.finite_rationalWeylGroup
  let _ := Finite.of_injective _ (T.leviRationalWeylEmbedding B).injective
  exact Nat.card_pos

private theorem mem_range_leviRationalWeylEmbedding_iff
    (hT : T.val ≤ B.leviSubgroup F)
    (k : Subgroup.normalizer (T.val : Set (GeneralLinear n F))) :
    Quotient.mk _ k ∈ range (T.leviRationalWeylEmbedding B) ↔ k.val ∈ B.leviSubgroup F := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h l =>
      change Quotient.mk _ (Subgroup.inclusion inf_le_left l) = Quotient.mk _ k at hq
      have h : l.val⁻¹ * k.val ∈ T.val := by
        have hrel := (QuotientGroup.leftRel_apply
          (s := T.val.subgroupOf (Subgroup.normalizer (T.val : Set (GeneralLinear n F))))
          (x := Subgroup.inclusion inf_le_left l) (y := k)).mp (Quotient.exact hq)
        exact hrel
      simpa only [mul_inv_cancel_left] using
        (B.leviSubgroup F).mul_mem l.property.2 (hT h)
  · intro hk
    exact ⟨Quotient.mk _ ⟨k.val, k.property, hk⟩, rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hT : T.val ≤ B.leviSubgroup F)

/-- The ordinary conjugation map with the torus coordinate restricted to the
ordered slope chamber. -/
def compactJacquetSlopeOrbitMap
    (p : LeftQuotient T.val × T.compactJacquetSlopePoints B hT) : GeneralLinear n F :=
  T.ordinaryOrbitMap (p.1, p.2.val)

private theorem ordinaryOrbitFiberEquiv_mem_chamber_iff
    (t : T.compactJacquetSlopePoints B hT) (x : GeneralLinear n F)
    (q : T.RationalWeylGroup) :
    (T.ordinaryOrbitFiberEquiv t.val x q).val.2 ∈ T.compactJacquetSlopePoints B hT ↔
      q ∈ range (T.leviRationalWeylEmbedding B) := by
  induction q using Quotient.inductionOn with
  | h k =>
    rw [T.mem_range_leviRationalWeylEmbedding_iff B hT k]
    let s := (T.ordinaryOrbitFiberEquiv t.val x (Quotient.mk _ k)).val.2
    have hs : s.val.val = k.val⁻¹ * t.val.val.val * k.val := rfl
    change s ∈ T.compactJacquetSlopePoints B hT ↔ _
    obtain ⟨m, hm, hm'⟩ := (T.mem_compactJacquetSlopePoints_iff B hT t.val).mp t.property
    rw [T.mem_compactJacquetSlopePoints_iff B hT s, hs, ← hm']
    constructor
    · rintro ⟨m', hch, he⟩
      exact (compactJacquetSlopeConjugacy F B B m m' k.val (hm' ▸ t.val.property)
        hm hch he.symm).2
    · rintro ⟨p, hp⟩
      refine ⟨p⁻¹ * m * p, (mem_compactJacquetSlopeChamber_conj_iff B p m).mpr hm, ?_⟩
      rw [map_mul, map_mul, map_inv, hp]

/-- A nonempty fiber of the restricted ordinary Weyl map is in bijection with
the rational Weyl group in the block Levi. -/
def compactJacquetSlopeOrbitFiberEquiv
    (t : T.compactJacquetSlopePoints B hT) (x : GeneralLinear n F) :
    T.LeviRationalWeylGroup B ≃
      {p // T.compactJacquetSlopeOrbitMap B hT p = x⁻¹ * t.val.val.val * x} := by
  let g := x⁻¹ * t.val.val.val * x
  let Fiber := {p // T.compactJacquetSlopeOrbitMap B hT p = g}
  let e := T.ordinaryOrbitFiberEquiv t.val x
  let i := T.leviRationalWeylEmbedding B
  let f (z : T.LeviRationalWeylGroup B) : Fiber :=
    ⟨((e (i z)).val.1, ⟨(e (i z)).val.2,
      (T.ordinaryOrbitFiberEquiv_mem_chamber_iff B hT t x (i z)).mpr ⟨z, rfl⟩⟩),
      (e (i z)).property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply i.injective
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun p : Fiber => (p.val.1, p.val.2.val)) hab
  · intro p
    let p' : {q // T.ordinaryOrbitMap q = g} := ⟨(p.val.1, p.val.2.val), p.property⟩
    let z := e.symm p'
    have he : e z = p' := e.apply_symm_apply p'
    have hz : (e z).val.2 ∈ T.compactJacquetSlopePoints B hT := he ▸ p.val.2.property
    obtain ⟨a, ha⟩ := (T.ordinaryOrbitFiberEquiv_mem_chamber_iff B hT t x z).mp hz
    have hp : e (i a) = p' := (congrArg e ha).trans he
    exact ⟨a, Subtype.ext (Prod.ext (congrArg (fun q => q.val.1) hp)
      (Subtype.ext (congrArg (fun q => q.val.2) hp)))⟩

end Langlands.BaseChange.WeylTorus

namespace Langlands.BaseChange

open GeneralLinear Jacquet QuotientIntegration Set

universe u

/-- Every nonempty fiber of the ordinary Weyl map on a chamber has cardinality
the positive order of the rational Weyl group in the Levi. -/
def CompactJacquetSlopeWeylFibersStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n) (T : WeylTorus F n)
    (hT : T.val ≤ B.leviSubgroup F),
    0 < Nat.card (T.LeviRationalWeylGroup B) ∧
      ∀ g ∈ range (T.compactJacquetSlopeOrbitMap B hT),
        Nat.card {p // T.compactJacquetSlopeOrbitMap B hT p = g} =
          Nat.card (T.LeviRationalWeylGroup B)

theorem compactJacquetSlopeWeylFibers : CompactJacquetSlopeWeylFibersStatement.{u} := by
  intro F _ _ _ _ n B T hT
  refine ⟨T.natCard_leviRationalWeylGroup_pos B, ?_⟩
  rintro g ⟨⟨q, t⟩, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap T.val x = q := ⟨q.out, Quotient.out_eq q⟩
  exact (Nat.card_congr (T.compactJacquetSlopeOrbitFiberEquiv B hT t x)).symm

end Langlands.BaseChange
