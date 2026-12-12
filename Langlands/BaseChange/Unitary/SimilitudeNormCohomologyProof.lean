import Langlands.BaseChange.Unitary.SimilitudeNormCohomologyExistence
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.ClassFieldTheory.Global.CyclicHasseNormProof
import Langlands.ClassFieldTheory.Global.IdeleNormBaseChangeProof

/-! # Localization and the quadratic obstruction in norm coordinates -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped IsMulCommutative NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

private local instance quadraticFiniteDimensional {F E : Type} [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : FiniteDimensional F E :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

private local instance quadraticAbelian {F E : Type} [Field F] [Field E] [CharZero F]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : IsAbelianGalois F E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := E ≃ₐ[F] E)).mul_comm x y⟩

private theorem quadraticGaloisCard {F E : Type} [Field F] [Field E] [CharZero F]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : Nat.card (E ≃ₐ[F] E) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

section Quadratic

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E]

local notation "prin[" F "]" => NumberField.IdeleGroup.principalSubgroup (𝓞 F) F
local notation "norm[" F "," E "]" => (ideleNorm (K := F) (L := E)).toMonoidHom

private def ideleArtin : Ideles F →* (E ≃ₐ[F] E) :=
  (Artin.arithmeticFiniteArtin F E).comp (QuotientGroup.mk' (prin[F]))

private theorem ideleArtin_surjective :
    Function.Surjective (ideleArtin (F := F) (E := E)) :=
  (Artin.arithmeticFiniteArtin_surjective F E).comp (QuotientGroup.mk'_surjective (prin[F]))

private theorem ideleArtin_ker :
    (ideleArtin (F := F) (E := E)).ker = prin[F] ⊔ (norm[F, E]).range := by
  ext a
  change Artin.arithmeticFiniteArtin F E (QuotientGroup.mk a) = 1 ↔ _
  rw [← MonoidHom.mem_ker, Artin.arithmeticFiniteArtin_ker_ideleClassNorm]
  constructor
  · rintro ⟨cl, hcl⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective cl
    have h : a / (norm[F, E]) b ∈ prin[F] := QuotientGroup.eq_iff_div_mem.mp hcl.symm
    exact Subgroup.mem_sup.mpr ⟨_, h, _, ⟨b, rfl⟩, div_mul_cancel _ _⟩
  · intro h
    obtain ⟨x, hx, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp h
    refine ⟨QuotientGroup.mk b, ?_⟩
    change (QuotientGroup.mk ((norm[F, E]) b) : IdeleClasses F) = QuotientGroup.mk (x * _)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hx]
    exact (one_mul (QuotientGroup.mk ((norm[F, E]) b) : IdeleClasses F)).symm

end Quadratic

private theorem pow_eq_if_dvd_two {A : Type} [Group A] (x : A) (hx : x ^ 2 = 1)
    (r : ℕ) : x ^ r = if 2 ∣ r then 1 else x := by
  classical
  split
  · obtain ⟨a, rfl⟩ := ‹2 ∣ r›
    rw [pow_mul, hx, one_pow]
  · have hr : r = 2 * (r / 2) + 1 := by omega
    conv_lhs => rw [hr]
    rw [pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

private theorem gcd_two_eq_if (r : ℕ) : Nat.gcd 2 r = if 2 ∣ r then 2 else 1 := by
  classical
  split
  · exact Nat.gcd_eq_left ‹2 ∣ r›
  · have h := Nat.gcd_dvd_left 2 r
    have h' := Nat.gcd_dvd_right 2 r
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact h
    · exact False.elim (‹¬ 2 ∣ r› (h ▸ h'))

section Cohomology

variable {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Field M] [NumberField M]
  [Algebra k K] [Algebra K P] [Algebra k M] [Algebra k P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P] [pushout : Algebra.IsPushout k M K P]
  [quadM : Algebra.IsQuadraticExtension k M] [quadP : Algebra.IsQuadraticExtension K P]
  [FiniteDimensional K P]

local notation "diag[" F "]" => NumberField.IdeleGroup.unitEmbedding (𝓞 F) F
local notation "prin[" F "]" => NumberField.IdeleGroup.principalSubgroup (𝓞 F) F
local notation "norm[" F "," E "]" => (ideleNorm (K := F) (L := E)).toMonoidHom
local notation "scalar[" F "," E "]" => (ideleInclusion (K := F) (L := E)).toMonoidHom
local notation "unitScalar" => Units.map (algebraMap k K).toMonoidHom
local notation "unitNorm" => LocalClassField.normUnits K P
local notation "ratDenom" => (unitNorm).range ⊔ (unitScalar).range
local notation "adDenom" => (norm[K, P]).range ⊔ (scalar[k, K]).range
local notation "obsDenom" => prin[K] ⊔ (norm[K, P]).range ⊔ (scalar[k, K]).range
local notation "auxDenom" => (norm[K, P]).range ⊔ ((scalar[k, K]).comp (diag[k])).range
local notation "baseDenom" => prin[k] ⊔ (norm[k, M]).range

omit [Algebra k P] [IsScalarTower k K P] quadP in
private theorem diag_mem_norm_sup (S : Subgroup (Ideles K))
    (hS : ((scalar[k, K]).comp (diag[k])).range ≤ S) :
    ratDenom ≤ ((norm[K, P]).range ⊔ S).comap (diag[K]) := by
  apply sup_le
  · rintro _ ⟨b, rfl⟩
    change (diag[K]) (Units.map (Algebra.norm K) b) ∈ (norm[K, P]).range ⊔ S
    rw [← ideleNorm_principal (K := K) (L := P)]
    exact Subgroup.mem_sup_left ⟨diag[P] b, rfl⟩
  · rintro _ ⟨a, rfl⟩
    change (diag[K]) (unitScalar a) ∈ (norm[K, P]).range ⊔ S
    rw [← ideleInclusion_diagonal (K := k) (L := K)]
    exact Subgroup.mem_sup_right (hS ⟨a, rfl⟩)

private def normLocalization :
    SimilitudeRationalNormCohomology k K P →* SimilitudeAdelicNormCohomology k K P :=
  QuotientGroup.map ratDenom adDenom (diag[K])
    (diag_mem_norm_sup (k := k) (K := K) (P := P) _ (by rintro _ ⟨b, rfl⟩; exact ⟨diag[k] b, rfl⟩))

private def quotientByPrincipalScalars :
    SimilitudeRationalNormCohomology k K P →* (Ideles K ⧸ auxDenom) :=
  QuotientGroup.map ratDenom auxDenom (diag[K]) (diag_mem_norm_sup _ le_rfl)

omit [Algebra k P] [IsScalarTower k K P] in
private theorem quotientByPrincipalScalars_injective :
    Function.Injective (quotientByPrincipalScalars (k := k) (K := K) (P := P)) := by
  apply (MonoidHom.ker_eq_bot_iff _).1
  refine le_antisymm ?_ bot_le
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H a =>
    change (QuotientGroup.mk ((diag[K]) a) : Ideles K ⧸ auxDenom) = 1 at hq
    have h := (QuotientGroup.eq_one_iff _).1 hq
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, he⟩ := Subgroup.mem_sup.mp h
    change ideleNorm (K := K) b * ideleInclusion (K := k) (L := K) ((diag[k]) c) =
      (diag[K]) a at he
    rw [ideleInclusion_diagonal] at he
    have hn : ideleNorm (K := K) b = (diag[K]) (a / unitScalar c) := by
      rw [map_div, ← he, mul_div_cancel_right]
    obtain ⟨d, hd⟩ := cyclicHasseNorm K P (a / unitScalar c) b hn
    change (QuotientGroup.mk a : SimilitudeRationalNormCohomology k K P) = 1
    apply (QuotientGroup.eq_one_iff _).2
    refine Subgroup.mem_sup.mpr ⟨unitNorm d, ⟨d, rfl⟩, _, ⟨c, rfl⟩, ?_⟩
    change Units.map (Algebra.norm K) d * unitScalar c = a
    rw [hd, div_mul_cancel]

include pushout in
omit quadM quadP [FiniteDimensional K P] in
private theorem baseDenom_le_comap :
    baseDenom ≤ (auxDenom).comap (scalar[k, K]) := by
  apply sup_le
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_sup_right ⟨a, rfl⟩
  · rintro _ ⟨b, rfl⟩
    change ideleInclusion (K := k) (L := K) (ideleNorm (K := k) b) ∈ auxDenom
    rw [← ideleNorm_baseChange (k := k) (K := K) (M := M) (P := P) b]
    exact Subgroup.mem_sup_left ⟨(scalar[M, P]) b, rfl⟩

include pushout quadM quadP in
private theorem finite_normLocalization_ker :
    Finite (normLocalization (k := k) (K := K) (P := P)).ker := by
  let e : (Ideles k ⧸ baseDenom) ≃* (M ≃ₐ[k] M) :=
    QuotientGroup.liftEquiv _ ideleArtin_surjective ideleArtin_ker.symm
  let : Finite (Ideles k ⧸ baseDenom) := Finite.of_injective e e.injective
  let j : (Ideles k ⧸ baseDenom) →* (Ideles K ⧸ auxDenom) :=
    QuotientGroup.map _ _ (scalar[k, K]) (baseDenom_le_comap (M := M))
  let f := quotientByPrincipalScalars (k := k) (K := K) (P := P)
  have hr (q : SimilitudeRationalNormCohomology k K P) :
      q ∈ (normLocalization (k := k) (K := K) (P := P)).ker → f q ∈ Set.range j := by
    induction q using QuotientGroup.induction_on with
    | H a =>
      intro ha
      change (QuotientGroup.mk ((diag[K]) a) : SimilitudeAdelicNormCohomology k K P) = 1 at ha
      have h := (QuotientGroup.eq_one_iff _).1 ha
      obtain ⟨v, hv, _, ⟨s, rfl⟩, hs⟩ := Subgroup.mem_sup.mp h
      refine ⟨QuotientGroup.mk s, ?_⟩
      change (QuotientGroup.mk ((scalar[k, K]) s) : Ideles K ⧸ auxDenom) =
        QuotientGroup.mk ((diag[K]) a)
      rw [← hs, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left hv)]
      exact (one_mul (QuotientGroup.mk ((scalar[k, K]) s) : Ideles K ⧸ auxDenom)).symm
  let f' (q : (normLocalization (k := k) (K := K) (P := P)).ker) : Set.range j :=
    ⟨f q.val, hr q.val q.prop⟩
  exact Finite.of_injective f' fun a b h =>
    Subtype.ext (quotientByPrincipalScalars_injective (congrArg Subtype.val h))

private def restriction : (P ≃ₐ[K] P) →* (M ≃ₐ[k] M) :=
  (AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom k)

include pushout in
omit [NumberField k] [NumberField K] [NumberField M] quadP
  [FiniteDimensional K P] in
private theorem restriction_injective :
    Function.Injective (restriction (k := k) (K := K) (P := P) (M := M)) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := (Algebra.IsPushout.equiv k M K P).surjective x
  induction z with
  | tmul m y =>
    have hm := congrArg (fun a : M ≃ₐ[k] M => algebraMap M P (a m)) h
    change algebraMap M P (((σ.restrictScalars k).restrictNormal M) m) =
      algebraMap M P (((τ.restrictScalars k).restrictNormal M) m) at hm
    simp only [AlgEquiv.restrictNormal_commutes] at hm
    have hM : σ (algebraMap M P m) = τ (algebraMap M P m) := hm
    simp only [Algebra.IsPushout.equiv_tmul, map_mul, AlgEquiv.commutes, hM]
  | add z w hz hw =>
    simp only [map_add, hz, hw]

private def artinViaNorm : Ideles K →* (M ≃ₐ[k] M) :=
  (ideleArtin (F := k) (E := M)).comp (norm[k, K])

omit pushout in
private theorem artinViaNorm_apply (a : Ideles K) :
    restriction (ideleArtin (F := K) (E := P) a) = artinViaNorm (k := k) (M := M) a :=
  Artin.arithmeticFiniteArtin_norm_restriction (K := k) (L := M) (M := K) (N := P)
    (QuotientGroup.mk a)

include pushout in
private theorem artinViaNorm_ker :
    (artinViaNorm (k := k) (K := K) (M := M)).ker = prin[K] ⊔ (norm[K, P]).range := by
  rw [← ideleArtin_ker (F := K) (E := P)]
  ext a
  change artinViaNorm (k := k) (M := M) a = 1 ↔ ideleArtin (F := K) (E := P) a = 1
  rw [← artinViaNorm_apply (P := P)]
  exact ⟨fun h => restriction_injective (h.trans (map_one _).symm),
    fun h => h ▸ map_one _⟩

include pushout quadP in
private theorem artinViaNorm_surjective :
    Function.Surjective (artinViaNorm (k := k) (K := K) (M := M)) := by
  have hr : Function.Surjective (restriction (k := k) (K := K) (P := P) (M := M)) :=
    ((Nat.bijective_iff_injective_and_card _).2
      ⟨restriction_injective, quadraticGaloisCard.trans quadraticGaloisCard.symm⟩).surjective
  intro b
  obtain ⟨c, rfl⟩ := hr b
  obtain ⟨a, rfl⟩ := ideleArtin_surjective (F := K) (E := P) c
  exact ⟨a, (artinViaNorm_apply a).symm⟩

private theorem artinViaNorm_scalar (n : ℕ) (hn : Module.finrank k K = n) (a : Ideles k) :
    artinViaNorm (k := k) (M := M) ((scalar[k, K]) a) =
      if 2 ∣ n then 1 else ideleArtin (F := k) (E := M) a := by
  change ideleArtin (F := k) (E := M) (ideleNorm (K := k) (ideleInclusion (L := K) a)) = _
  rw [ideleNorm_ideleInclusion, hn, map_pow]
  apply pow_eq_if_dvd_two
  rw [← quadraticGaloisCard (F := k) (E := M)]
  exact pow_card_eq_one'

include pushout quadP in
private theorem obstructionCocentre (n : ℕ) (hn : Module.finrank k K = n) :
    ∃ c : SimilitudeNormObstruction k K P →* (M ≃ₐ[k] M),
      (∀ a : Ideles K, c (similitudeObstructionOfIdele k K P a) =
        if 2 ∣ n then Artin.arithmeticFiniteArtin k M (QuotientGroup.mk (ideleNorm (K := k) a))
        else 1) ∧ Function.Injective c ∧ Nat.card (SimilitudeNormObstruction k K P) = Nat.gcd 2 n := by
  classical
  let f := artinViaNorm (k := k) (K := K) (M := M)
  have hker : f.ker = prin[K] ⊔ (norm[K, P]).range := artinViaNorm_ker
  by_cases h : 2 ∣ n
  · have hs : (scalar[k, K]).range ≤ f.ker := by
      rintro _ ⟨b, rfl⟩
      exact (artinViaNorm_scalar n hn b).trans (ite_eq_left h)
    have hden : obsDenom = f.ker := by
      rw [← hker, sup_eq_left.mpr hs]
    let e : SimilitudeNormObstruction k K P ≃* (M ≃ₐ[k] M) :=
      QuotientGroup.liftEquiv _ (artinViaNorm_surjective (P := P)) hden
    refine ⟨e.toMonoidHom, ?_, e.injective, ?_⟩
    · intro a
      rw [ite_eq_left h]
      rfl
    · rw [Nat.card_congr e.toEquiv, quadraticGaloisCard, Nat.gcd_eq_left h]
  · have htop : obsDenom = ⊤ := by
      refine top_unique fun a _ => ?_
      obtain ⟨b, hb⟩ := ideleArtin_surjective (F := k) (E := M) (f a)
      have hs : f ((scalar[k, K]) b) = f a :=
        (artinViaNorm_scalar n hn b).trans ((ite_eq_right h).trans hb)
      have ha : a / (scalar[k, K]) b ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_div, hs, div_self']
      refine Subgroup.mem_sup.mpr ⟨_, ?_, _, ⟨b, rfl⟩, div_mul_cancel _ _⟩
      rwa [← hker]
    have : Subsingleton (SimilitudeNormObstruction k K P) :=
      QuotientGroup.subsingleton_iff.mpr htop
    exact ⟨1, fun _ => (ite_eq_right h).symm, fun _ _ _ => Subsingleton.elim _ _,
      Nat.card_unique.trans ((gcd_two_eq_if n).trans (ite_eq_right h)).symm⟩

private theorem upperKernelOrder {Q A : Type} [Group Q] [CommGroup A] (c : Q →* A)
    (hc : Function.Injective c) (hsq : ∀ a : A, a ^ 2 = 1)
    (n l : ℕ) (hcard : Nat.card Q = Nat.gcd 2 n) :
    Nat.card ((powMonoidHom l).comp c).ker = Nat.gcd (Nat.gcd 2 n) l := by
  classical
  have hp (x : A) : x ^ l = if 2 ∣ l then 1 else x := pow_eq_if_dvd_two x (hsq x) l
  by_cases h : 2 ∣ l
  · have htop : ((powMonoidHom l).comp c).ker = ⊤ :=
      top_unique fun a _ => (hp (c a)).trans (ite_eq_left h)
    rw [htop, Subgroup.card_top, hcard, Nat.gcd_eq_left ((Nat.gcd_dvd_left 2 n).trans h)]
  · have hbot : ((powMonoidHom l).comp c).ker = ⊥ := by
      refine le_antisymm (fun a ha => ?_) bot_le
      change (c a) ^ l = 1 at ha
      rw [hp, ite_eq_right h] at ha
      exact hc (ha.trans (map_one _).symm)
    rw [hbot, Subgroup.card_bot, gcd_two_eq_if n]
    split
    · rw [gcd_two_eq_if, ite_eq_right h]
    · exact (Nat.gcd_one_left _).symm

include pushout quadP in
/-- The localization and obstruction maps for a quadratic compositum. -/
theorem similitudeNormCohomologyMaps (n l : ℕ) (hn : Module.finrank k K = n) :
    Nonempty (SimilitudeNormCohomologyMaps k K P M n l) := by
  obtain ⟨c, hc, hi, hcard⟩ := obstructionCocentre (k := k) (K := K) (M := M) (P := P) n hn
  have hsq (a : M ≃ₐ[k] M) : a ^ 2 = 1 := by
    rw [← quadraticGaloisCard (F := k) (E := M)]
    exact pow_card_eq_one'
  exact ⟨{
    localization := normLocalization
    localization_mk := fun _ => rfl
    finiteKernel := finite_normLocalization_ker (M := M)
    cocentre := c
    cocentre_mk := hc
    cocentreInjective := hi
    obstructionOrder := hcard
    upperCocentre := (powMonoidHom l).comp c
    upperCocentre_eq := fun _ => rfl
    upperKernelOrder := upperKernelOrder c hi hsq n l hcard }⟩

end Cohomology

/-- The norm coordinates supply all localization and obstruction data for
a quadratic compositum. -/
theorem similitudeNormCohomologyExistence : SimilitudeNormCohomologyExistence := by
  intro k K P M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n l hn
  exact similitudeNormCohomologyMaps (k := k) (K := K) (P := P) (M := M) n l hn

end Langlands.BaseChange.Unitary
