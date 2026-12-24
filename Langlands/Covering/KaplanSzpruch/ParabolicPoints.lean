import Langlands.Covering.KaplanSzpruch.LocalSplittings
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.Rational.UnipotentPointPowers
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Dynamic.UnipotentExponent
import Langlands.GroupTheory.NilpotentPowerSection
import Langlands.BruhatTits.Unipotent.CocharacterContraction

/-! # Contraction and extraction of roots on rational parabolic radicals -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Dynamic
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Covering.KaplanSzpruch

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {P U : Subgroup (rationalPoints G)}

theorem IsParabolicPair.dynamic (h : IsParabolicPair (G := G) P U)
    (hG : IsConnectedReductive G) :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
      P = (parabolic χ).carrier (Over.mk (𝟙 _)) ∧ U = unipotentPoints χ := by
  obtain ⟨Q, V, q, r, hq, hr, rfl, rfl⟩ := h
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G hG Q q hq.isClosedSubgroup).mp hq
  have hu := range_comp_radical_eq_unipotent_of_reductive hG χ q
    ⟨hq.isClosedSubgroup.mono_overHom, hχ⟩ r hr
  let ev := fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _))
  exact ⟨χ, congrArg ev hχ, congrArg ev hu⟩

private theorem unipotent_pow_surjective [CharZero F]
    {V : GroupScheme (Spec (CommRingCat.of F))} (hV : IsUnipotent V)
    [IsAffineHom V.X.hom] [LocallyOfFiniteType V.X.hom] (j : V ⟶ G)
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : (rationalPoints.map j).range => x ^ n) := by
  obtain ⟨q, hq⟩ := unipotentPointPowers F V hV inferInstance inferInstance n hn
  let e := GaloisPointComparison.rationalCoeffEquiv F V
  rintro ⟨_, y, rfl⟩
  let z : rationalPoints V := e.symm (e y ≫ q)
  have hz : z ^ n = y := by
    apply e.injective
    rw [map_pow, show e z = e y ≫ q from e.apply_symm_apply _]
    exact (hq _ (e y)).1
  refine ⟨⟨_, z, rfl⟩, Subtype.ext ?_⟩
  exact (map_pow (rationalPoints.map j) z n).symm.trans (congrArg _ hz)

/-- Every exponent invertible in the field is surjective on the point radical. -/
theorem IsParabolicPair.pow_surjective (h : IsParabolicPair (G := G) P U)
    (hG : IsConnectedReductive G) (n : ℕ) (hn : (n : F) ≠ 0) :
    Function.Surjective (fun x : U => x ^ n) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · let : Fact p.Prime := ⟨hprime⟩
    obtain ⟨χ, _, rfl⟩ := h.dynamic hG
    obtain ⟨e, he⟩ := exists_pow_eq_one_of_mem_unipotent (G := G) p
    have hc : n.Coprime p := (hprime.coprime_iff_not_dvd.mpr
      (fun hd => hn ((CharP.cast_eq_zero_iff F p n).mpr hd))).symm
    intro x
    have hx : x ^ (p ^ e) = 1 := Subtype.ext (he χ _ x.val x.property)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
      ((hc.pow_right e).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx))
    exact ⟨x ^ m, by change (x ^ m) ^ n = x; rw [← pow_mul, mul_comm, pow_mul, hm]⟩
  · let := CharP.charP_to_charZero F
    obtain ⟨Q, V, q, r, hq, hr, _, rfl⟩ := h
    let : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
    let : IsClosedImmersion r.hom.hom.left := hr.isClosedSubgroup
    let : IsAffineHom Q.X.hom := by rw [← Over.w q.hom.hom]; infer_instance
    let : IsAffineHom V.X.hom := by rw [← Over.w r.hom.hom]; infer_instance
    let : Smooth V.X.hom := hr.smooth
    exact unipotent_pow_surjective hr.isUnipotent (r ≫ q) n
      (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))

section Topological

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left]

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem IsParabolicPair.lift_unique (h : IsParabolicPair (G := G) P U)
    (hG : IsConnectedReductive G) {E : Type*} [Group E] [TopologicalSpace E]
    {π : E →* rationalPoints G} (hz : π.ker ≤ Subgroup.center E)
    (hn : (Nat.card π.ker : F) ≠ 0) (s t : U →* E) (hs : IsLift π U s) (ht : IsLift π U t) :
    s = t := by
  ext x
  obtain ⟨y, rfl⟩ := h.pow_surjective hG _ hn x
  rw [map_pow, map_pow]
  apply Langlands.pow_eq_of_map_eq_of_central_kernel _ π hz _ ((hs.2 y).trans (ht.2 y).symm)
  intro z hz'
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz'⟩ : π.ker)))

/-- A contracting element of the parabolic, central in its dynamic Levi. -/
theorem IsParabolicPair.contraction (h : IsParabolicPair (G := G) P U)
    (hG : IsConnectedReductive G) :
    U ≤ P ∧ (∀ p ∈ P, ∀ x ∈ U, p * x * p⁻¹ ∈ U) ∧
    ∃ g ∈ P, (∀ x : U, Tendsto (fun p : ℕ × U => g ^ p.1 * p.2.val * (g ^ p.1)⁻¹)
      (atTop ×ˢ 𝓝 x) (𝓝 1)) ∧
      ∀ p ∈ P, ∃ x ∈ U, ∃ m ∈ P, Commute m g ∧ p = x * m := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨χ, rfl, rfl⟩ := h.dynamic hG
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  refine ⟨unipotent_le_parabolic χ _, fun _ hp _ hx => conj_mem_unipotent χ hp hx,
    cocharPoint χ t, centralizer_le_parabolic χ _ (cocharPoint_mem_centralizer χ t),
    tendsto_cocharPoint_pow_conj χ t ht, ?_⟩
  intro p hp
  obtain ⟨m, hm⟩ := exists_hasLimit χ hp
  have hz := hm.mem_centralizer χ
  refine ⟨p * m⁻¹, ?_, m, centralizer_le_parabolic χ _ hz, commute_cocharPoint χ hz t,
    (inv_mul_cancel_right _ _).symm⟩
  have hu := hm.mul χ (hasLimit_of_mem_centralizer χ hz).inv
  rwa [mul_inv_cancel] at hu

end Topological

end Langlands.Covering.KaplanSzpruch
