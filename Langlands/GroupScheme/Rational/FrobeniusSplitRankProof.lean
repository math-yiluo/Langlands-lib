import Langlands.GroupScheme.Rational.FrobeniusSplitRankClosure
import Langlands.GroupScheme.Rational.FrobeniusSplitRankTorus

/-! # The split rank bound from Frobenius on geometric points -/

noncomputable section

universe u r

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GaloisPointComparison IdentityComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace FrobeniusSplitRank

/-- Restrict the data along an injection containing a fixed positive power of
every element of the original subgroup. Divisibility preserves surjectivity. -/
private theorem restrict {X Y : Type*} [Group X] [Group Y] {I : Type r}
    {Ω : Type r} [Field Ω] [IsAlgClosed Ω] {p q : ℕ}
    (f : X →* Y) (hf : Function.Injective f) (H : Subgroup Y)
    (hpow : ∃ n : ℕ, 0 < n ∧ ∀ y ∈ H, y ^ n ∈ f.range)
    (a : X → X) (b : Y → Y) (hab : ∀ x, b (f x) = f (a x))
    (π : H →* (I → Ωˣ)) (hs : Function.Surjective π)
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (p ^ m) = 1)
    (hφ : ∀ x : H, ∃ y : H, y.val = b x.val ∧ π y = π x ^ q) :
    ∃ ρ : H.comap f →* (I → Ωˣ), Function.Surjective ρ ∧
      (∀ x, ρ x = 1 → ∃ m : ℕ, x ^ (p ^ m) = 1) ∧
      (∀ x : H.comap f, ∃ y : H.comap f, y.val = a x.val ∧ ρ y = ρ x ^ q) := by
  let j := f.subgroupComap H
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  refine ⟨π.comp j, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨n, hn, h⟩ := hpow
    obtain ⟨t, ht⟩ := exists_root z hn
    obtain ⟨x, rfl⟩ := hs t
    obtain ⟨u, hu⟩ := h x.val x.property
    let y : H.comap f := ⟨u, show f u ∈ H from hu.symm ▸ H.pow_mem x.property n⟩
    have hy : j y = x ^ n := Subtype.ext hu
    exact ⟨y, by rw [MonoidHom.comp_apply, hy, map_pow, ht]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := hker (j x) hx
    exact ⟨m, hj (by rw [map_pow, hm, map_one])⟩
  · intro x
    obtain ⟨y, hy, he⟩ := hφ (j x)
    have heq : y.val = f (a x.val) := hy.trans (hab _)
    let z : H.comap f := ⟨a x.val, show f (a x.val) ∈ H from heq ▸ y.property⟩
    have hz : j z = y := Subtype.ext heq.symm
    exact ⟨z, rfl, by rw [MonoidHom.comp_apply, hz]; exact he⟩

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]

local notation "B" => GroupScheme.baseChange (baseMap k K)
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

omit [Fintype k] in
/-- After field extension the actual inclusion of the identity component
contains a common positive power of every geometric point. -/
private theorem neutral_powers (K : Type u) [Field K] [Algebra k K]
    (D : GroupScheme (Spec (CommRingCat.of k))) [Smooth D.X.hom] [IsAffineHom D.X.hom] :
    ∃ n : ℕ, 0 < n ∧ ∀ y : rationalPoints (baseChanged k K D),
      y ^ n ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map
        (identityComponentι D))).range := by
  let DK := baseChanged k K D
  refine ⟨Nat.card (RationalComponentQuotient DK), Nat.card_pos, fun y => ?_⟩
  have h : y ^ Nat.card (RationalComponentQuotient DK) ∈ (rationalComponentProjection DK).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  rw [ker_rationalComponentProjection] at h
  obtain ⟨z, hz⟩ := (mem_rationalIdentitySubgroup _ _).mp h
  refine ⟨z ≫ (baseChangeIso D (algebraMap k K)).inv.hom.hom, ?_⟩
  rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp]
  exact hz

/-- Solvability of the geometric points follows from the p-primary kernel.
Reflection yields solvability in the group scheme sense. -/
private theorem solvable_of_dense (D : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth D.X.hom] [IsAffineHom D.X.hom]
    (H : Subgroup (rationalPoints (baseChanged k K D)))
    (hd : Dense (rationalPointImage (baseChanged k K D) H))
    {A : Type r} [CommGroup A] (π : H →* A)
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1) :
    IsSolvableGroupScheme D := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K (ringChar k) := charP_of_injective_ringHom (algebraMap k K).injective _
  have : Flat (baseMap k K) := (fieldExtension_fpqc k K).2.1
  have : Surjective (baseMap k K) := (fieldExtension_fpqc k K).1
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  apply IsSolvableGroupScheme.of_baseChange (baseMap k K) inferInstance inferInstance
  rw [isSolvableGroupScheme_iff_isSolvable_points]
  have := solvable_closure H π hker
  let f := (MonoidHom.id (rationalPoints (baseChanged k K D))).codRestrict
    (pointClosureSubgroup (baseChanged k K D) H) (fun x => hd (x.left (IsLocalRing.closedPoint K)))
  exact Group.isSolvable_of_isSolvable_injective (f := f) fun _ _ h => congrArg Subtype.val h

/-- Take the closure, pass to its neutral component and use the comparison
for a dense subgroup of a connected group. -/
private theorem rank (G : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] {I : Type r} [Finite I]
    {Ω : Type r} [Field Ω] [IsAlgClosed Ω] (hchar : ringChar Ω = ringChar k)
    (H : Subgroup (rationalPoints (baseChanged k K G))) (π : H →* (I → Ωˣ))
    (hs : Function.Surjective π)
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (hφ : ∀ x : H, ∃ y : H, y.val = rationalConjugate k K G φ x.val ∧
      π y = π x ^ Nat.card k) : (Nat.card I : ℕ∞) ≤ splitRank G := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  obtain ⟨D, i, hi, hD, he⟩ := exists_closure H (by
    intro x hx
    obtain ⟨y, hy, _⟩ := hφ ⟨x, hx⟩
    exact hy ▸ y.property)
  have : Smooth D.X.hom := hD
  have : IsAffineHom D.X.hom := hi.isAffineHom
  let E := identityComponent D
  let j := identityComponentι D
  have hj : IsClosedSubgroup j := isClosedSubgroup_identityComponentι D
  refine le_trans ?_ (splitRank_le_of_isClosedSubgroup (j ≫ i) (hj.comp hi))
  let H' := H.comap (rationalPoints.map ((B).map i))
  have hd := dense_of_closure (hi.baseChange (baseMap k K)) H he
  have hd' := dense_of_open (hj.baseChange (baseMap k K)) H' hd
  obtain ⟨ρ, hρ, hρk, hρφ⟩ := restrict (rationalPoints.map ((B).map i))
    (points_injective (hi.baseChange _)) H (by
      refine ⟨1, one_pos, fun y hy => ?_⟩
      rw [pow_one, he]
      exact le_pointClosureSubgroup H hy)
    (rationalConjugate k K D φ) (rationalConjugate k K G φ)
    (rationalConjugate_naturality k K i φ) π hs hker hφ
  obtain ⟨n, hn, hn'⟩ := neutral_powers K D
  obtain ⟨ρ', hρ', hρk', hρφ'⟩ := restrict (rationalPoints.map ((B).map j))
    (points_injective (hj.baseChange _)) H' ⟨n, hn, fun y _ => hn' y⟩
    (rationalConjugate k K E φ) (rationalConjugate k K D φ)
    (rationalConjugate_naturality k K j φ) ρ hρ hρk hρφ
  exact dense_rank hchar _ hd' ρ' hρ' hρk' hρφ' (solvable_of_dense E _ hd' ρ' hρk')

end FrobeniusSplitRank

open FrobeniusSplitRank in
/-- A split Frobenius quotient of geometric points with p-primary kernel
bounds the split rank from below. -/
theorem frobeniusSplitRank : FrobeniusSplitRankStatement.{u,r} := by
  intro k K _ _ _ _ _ G _ _ σ hσ Ω _ _ hc I _ H π hs hk hφ
  let := Fintype.ofFinite k
  have he : σ = FiniteField.frobeniusAlgEquivOfAlgebraic k K := by
    ext a
    rw [hσ, Nat.card_eq_fintype_card]
    rfl
  subst σ
  let e := baseChangeCoeffEquiv k K G
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  obtain ⟨ρ, hρ, hρk, hρφ⟩ := FrobeniusSplitRank.restrict e.toMonoidHom e.injective H
    ⟨1, one_pos, fun y _ => e.surjective (y ^ 1)⟩
    (rationalConjugate k K G φ) (GaloisPoint.conjugate k K G φ)
    (fun x => (baseChangeCoeffEquiv_rationalConjugate k K G φ x).symm) π hs hk hφ
  exact FrobeniusSplitRank.rank G hc _ ρ hρ hρk hρφ

end Langlands.GroupScheme
