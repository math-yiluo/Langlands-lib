import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases
import Langlands.Covering.KazhdanPatterson.KPSegmentDualSupport
import Langlands.Covering.KazhdanPatterson.KPCuspidalSegmentDuality

/-! # Weak classes on the line of a dual segment

Passing to smooth duals reverses the cuspidal line: the twist `ρ^∨ν_ρ^{-x}` on the line of the
dual segment `Δ^∨` is the smooth dual of the twist `ρν_ρ^x` on the line of `Δ`, and weakly
equivalent irreducible representations have weakly equivalent duals. Hence equal weak classes on
the lines of `Δ` and `Δ'` at `x` and `y` give equal weak classes on the lines of `Δ^∨` and `Δ'^∨`
at `-x` and `-y`, and an identification of the line of `Δ₂` with the line of `Δ₁` shifted by `k`
(equal weak classes at `y` and `y + k` for every `y`) gives the identification of the lines of
`Δ₂^∨` and `Δ₁^∨` shifted by `-k`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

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

omit [NeZero n] in
/-- Irreducible representations with the same weak class have smooth duals with the same weak
class, for the inverse coefficient character. -/
theorem kpWeakClassOf_contragredient_eq {s t : ℕ} {x : 𝓡 s} {y : 𝓡 t}
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hy : letI := (D t).topology; y.obj.IsIrreducible)
    (hx' : letI := (D s).topology; letI := (D s).isTopologicalGroup
      x.contragredient.obj.IsIrreducible)
    (hy' : letI := (D t).topology; letI := (D t).isTopologicalGroup
      y.contragredient.obj.IsIrreducible)
    (h : kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy) :
    (letI := (D s).topology; letI := (D s).isTopologicalGroup
      kpWeakClassOf hn K H c D ε.inverse x.contragredient hx') =
    (letI := (D t).topology; letI := (D t).isTopologicalGroup
      kpWeakClassOf hn K H c D ε.inverse y.contragredient hy') := by
  have hst : s = t := congrArg Sigma.fst h
  subst hst
  let _ := (D s).topology
  let _ := (D s).isTopologicalGroup
  have hw := (kpWeakClassOf_eq_iff hx hy).mp h
  exact (kpWeakClassOf_eq_iff hx' hy').mpr
    (IsKPWeaklyEquivalent.contragredient _ _ _ _ _ hn hw)

omit [NeZero n] in
set_option maxHeartbeats 600000 in
/-- The weak class at the coordinate `-x` of the line of the dual segment `Δ^∨` is the weak class
of the smooth dual of the twist `ρν_ρ^x` of the base of `Δ`. -/
theorem KPCuspidalSegment.weakClassAt_contragredient
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (x : ℤ)
    (hv : letI := (D (Δ.interval x 1 Nat.one_pos).val.rank).topology
      letI := (D (Δ.interval x 1 Nat.one_pos).val.rank).isTopologicalGroup
      ((Δ.interval x 1 Nat.one_pos).val.member 0).contragredient.obj.IsIrreducible) :
    Δ.contragredient.weakClassAt (-x) =
      (letI := (D (Δ.interval x 1 Nat.one_pos).val.rank).topology;
        letI := (D (Δ.interval x 1 Nat.one_pos).val.rank).isTopologicalGroup;
        kpWeakClassOf hn K H c D ε.inverse
          ((Δ.interval x 1 Nat.one_pos).val.member 0).contragredient hv) := by
  let _ := (D (Δ.interval x 1 Nat.one_pos).val.rank).topology
  let _ := (D (Δ.interval x 1 Nat.one_pos).val.rank).isTopologicalGroup
  let i : Fin (Δ.interval x 1 Nat.one_pos).val.length := ⟨0, Nat.one_pos⟩
  have h₂ := KPSegment.member_isIrreducible (Δ.interval x 1 Nat.one_pos).contragredient.val
    i.rev (Δ.interval x 1 Nat.one_pos).contragredient.property.1.1
  have heq : (Δ.contragredient.interval (-x) 1 Nat.one_pos).val.member 0 =
      (Δ.interval x 1 Nat.one_pos).val.contragredient.member i.rev := by
    simp only [KPSegment.member, KPCuspidalSegment.interval, KPCuspidalSegment.contragredient_val,
      KPSegment.contragredient]
    congr 3
    simp [i]
  calc Δ.contragredient.weakClassAt (-x)
      = kpWeakClassOf hn K H c D ε.inverse
          ((Δ.interval x 1 Nat.one_pos).val.contragredient.member i.rev) h₂ :=
        kpWeakClassOf_eq_of_eq heq _ h₂
    _ = _ := (kpWeakClassOf_eq_of_iso hv h₂
          (KPSegment.memberContragredientIso (Δ.interval x 1 Nat.one_pos).val i)).symm

omit [NeZero n] in
set_option maxHeartbeats 600000 in
/-- Equal weak classes at `x` and `y` on the lines of `Δ` and `Δ'` give equal weak classes at `-x`
and `-y` on the lines of the dual segments. -/
theorem KPCuspidalSegment.weakClassAt_contragredient_eq
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} {x y : ℤ}
    (h : Δ.weakClassAt x = Δ'.weakClassAt y) :
    Δ.contragredient.weakClassAt (-x) = Δ'.contragredient.weakClassAt (-y) := by
  let _ := (D (Δ.interval x 1 Nat.one_pos).val.rank).topology
  let _ := (D (Δ.interval x 1 Nat.one_pos).val.rank).isTopologicalGroup
  let _ := (D (Δ'.interval y 1 Nat.one_pos).val.rank).topology
  let _ := (D (Δ'.interval y 1 Nat.one_pos).val.rank).isTopologicalGroup
  let i : Fin (Δ.interval x 1 Nat.one_pos).val.length := ⟨0, Nat.one_pos⟩
  let j : Fin (Δ'.interval y 1 Nat.one_pos).val.length := ⟨0, Nat.one_pos⟩
  have hv := kpGenuine_isIrreducible_of_iso
    (KPSegment.memberContragredientIso (Δ.interval x 1 Nat.one_pos).val i).symm
    (KPSegment.member_isIrreducible (Δ.interval x 1 Nat.one_pos).contragredient.val
      i.rev (Δ.interval x 1 Nat.one_pos).contragredient.property.1.1)
  have hv' := kpGenuine_isIrreducible_of_iso
    (KPSegment.memberContragredientIso (Δ'.interval y 1 Nat.one_pos).val j).symm
    (KPSegment.member_isIrreducible (Δ'.interval y 1 Nat.one_pos).contragredient.val
      j.rev (Δ'.interval y 1 Nat.one_pos).contragredient.property.1.1)
  have hx := KPSegment.member_isIrreducible (Δ.interval x 1 Nat.one_pos).val 0
    (Δ.interval x 1 Nat.one_pos).property.1.1
  have hy := KPSegment.member_isIrreducible (Δ'.interval y 1 Nat.one_pos).val 0
    (Δ'.interval y 1 Nat.one_pos).property.1.1
  have h' : kpWeakClassOf hn K H c D ε _ hx = kpWeakClassOf hn K H c D ε _ hy := h
  exact (Δ.weakClassAt_contragredient x hv).trans
    ((kpWeakClassOf_contragredient_eq hx hy hv hv' h').trans
      (Δ'.weakClassAt_contragredient y hv').symm)

omit [NeZero n] in
/-- A weak containment relation with offset `k` between the lines of `Δ₂` and `Δ₁` gives the
relation with offset `-k` between the lines of the dual segments. -/
theorem KPCuspidalSegment.weakClassAt_contragredient_offset
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {k : ℤ}
    (hk : ∀ y : ℤ, Δ₂.weakClassAt y = Δ₁.weakClassAt (y + k)) (y : ℤ) :
    Δ₂.contragredient.weakClassAt y = Δ₁.contragredient.weakClassAt (y + -k) := by
  have h := KPCuspidalSegment.weakClassAt_contragredient_eq (hk (-y))
  rwa [neg_neg, show -(-y + k) = y + -k by ring] at h

end Langlands.KazhdanPatterson
