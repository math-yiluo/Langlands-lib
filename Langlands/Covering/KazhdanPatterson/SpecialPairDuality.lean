import Langlands.Covering.KazhdanPatterson.SpecialPair

/-! # The commutator duality of a special pair -/

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open Subgroup

universe u

section CharacterCount

/-- If `X` is finite and there are injective homomorphisms `X → Hom(Y, ℂˣ)` and
`Y → Hom(X, ℂˣ)`, then `Y` is finite, `X` and `Y` have the same order, and both homomorphisms are
bijective. -/
theorem finite_and_bijective_of_injective {X Y : Type*} [Group X] [Group Y] [Finite X]
    (f : X →* (Y →* ℂˣ)) (g : Y →* (X →* ℂˣ)) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Finite Y ∧ Nat.card X = Nat.card Y ∧ Function.Bijective f ∧ Function.Bijective g := by
  let cX : CommGroup X :=
    { (inferInstance : Group X) with
      mul_comm := fun a b => hf (by rw [map_mul, map_mul]; exact mul_comm (f a) (f b)) }
  let cY : CommGroup Y :=
    { (inferInstance : Group Y) with
      mul_comm := fun a b => hg (by rw [map_mul, map_mul]; exact mul_comm (g a) (g b)) }
  have := hasEnoughRootsOfUnity_complex X
  have hXc : Nat.card (X →* ℂˣ) = Nat.card X :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity X ℂ
  have : Finite (X →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hXc]; exact Nat.card_pos.ne')
  have hYf : Finite Y := Finite.of_injective g hg
  have := hasEnoughRootsOfUnity_complex Y
  have hYc : Nat.card (Y →* ℂˣ) = Nat.card Y :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Y ℂ
  have : Finite (Y →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hYc]; exact Nat.card_pos.ne')
  have h1 : Nat.card X ≤ Nat.card Y := (Nat.card_le_card_of_injective f hf).trans_eq hYc
  have h2 : Nat.card Y ≤ Nat.card X := (Nat.card_le_card_of_injective g hg).trans_eq hXc
  have hcard := le_antisymm h1 h2
  exact ⟨hYf, hcard, (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.trans hYc.symm⟩,
    (Nat.bijective_iff_injective_and_card g).mpr ⟨hg, hcard.symm.trans hXc.symm⟩⟩

end CharacterCount

section MixedPairing

variable {G : Type u} [Group G] {A M : Subgroup G} (hAc : A ≤ center G)
  (hM : ∀ g : G, ∀ n ∈ M, ⁅g, n⁆ ∈ A)

/-- For `g ∈ G`, the homomorphism `n ↦ ⁅g, n⁆` from `M` to `A`. -/
def mixedCommutatorLeft (g : G) : M →* A where
  toFun n := ⟨⁅g, (n : G)⁆, hM g n n.2⟩
  map_one' := Subtype.ext (commutatorElement_one_right g)
  map_mul' n n' := Subtype.ext <| by
    change ⁅g, (n : G) * n'⁆ = ⁅g, (n : G)⁆ * ⁅g, (n' : G)⁆
    have hz := Subgroup.mem_center_iff.mp (hAc (hM g n' n'.2))
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ (n : G), hz (n : G), ← mul_assoc,
      mul_inv_cancel_right]

@[simp]
theorem coe_mixedCommutatorLeft (g : G) (n : M) :
    (mixedCommutatorLeft hAc hM g n : G) = ⁅g, (n : G)⁆ := rfl

/-- For `n ∈ M`, the homomorphism `g ↦ ⁅g, n⁆` from `G` to `A`. -/
def mixedCommutatorRight (n : M) : G →* A where
  toFun g := ⟨⁅g, (n : G)⁆, hM g n n.2⟩
  map_one' := Subtype.ext (commutatorElement_one_left _)
  map_mul' g g' := Subtype.ext <| by
    change ⁅g * g', (n : G)⁆ = ⁅g, (n : G)⁆ * ⁅g', (n : G)⁆
    have hz := Subgroup.mem_center_iff.mp (hAc (hM g' n n.2))
    rw [commutatorElement_mul_left_eq_conj_mul, hz g, mul_inv_cancel_right]
    exact (hz _).symm

@[simp]
theorem coe_mixedCommutatorRight (n : M) (g : G) :
    (mixedCommutatorRight hAc hM n g : G) = ⁅g, (n : G)⁆ := rfl

include hAc hM in
/-- `Z_G(M)` is normal when every commutator `⁅g, n⁆` with `n ∈ M` is central. -/
theorem normal_centralizer_of_commutator_mem : (centralizer (M : Set G)).Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have hz := Subgroup.mem_center_iff.mp (hAc (hM g⁻¹ n hn))
  have hc : (g⁻¹ * n * g) * x = x * (g⁻¹ * n * g) := by
    have e : g⁻¹ * n * g = ⁅g⁻¹, n⁆ * n := by rw [commutatorElement_def]; group
    rw [e, mul_assoc, hx n hn, ← mul_assoc, ← hz x, mul_assoc]
  calc n * (g * x * g⁻¹) = g * ((g⁻¹ * n * g) * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * n * g)) * g⁻¹ := by rw [hc]
    _ = g * x * g⁻¹ * n := by group

include hAc hM in
/-- Every commutator of two elements of `G` centralizes `M`. -/
theorem commutatorElement_mem_centralizer (g g' : G) : ⁅g, g'⁆ ∈ centralizer (M : Set G) := by
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
  intro n hn
  have h1 := map_commutatorElement (mixedCommutatorRight hAc hM ⟨n, hn⟩) g g'
  have h2 : ⁅mixedCommutatorRight hAc hM ⟨n, hn⟩ g, mixedCommutatorRight hAc hM ⟨n, hn⟩ g'⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr
      (Subtype.ext (Subgroup.mem_center_iff.mp (hAc (hM g' n hn)) ⁅g, n⁆))
  rw [h2] at h1
  exact congrArg Subtype.val h1

include hAc hM in
/-- `g ^ |A|` centralizes `M` for every `g ∈ G`. -/
theorem pow_card_mem_centralizer (g : G) : g ^ Nat.card A ∈ centralizer (M : Set G) := by
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
  intro n hn
  have h1 := map_pow (mixedCommutatorRight hAc hM ⟨n, hn⟩) g (Nat.card A)
  rw [pow_card_eq_one'] at h1
  exact congrArg Subtype.val h1

include hAc hM in
/-- `n ^ |A|` is central in `G` for every `n ∈ M`. -/
theorem pow_card_mem_center {n : G} (hn : n ∈ M) : n ^ Nat.card A ∈ center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 := map_pow (mixedCommutatorLeft hAc hM g) ⟨n, hn⟩ (Nat.card A)
  rw [pow_card_eq_one'] at h1
  exact commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val h1)

include hAc hM in
/-- With `Z_G(M)` normal, `G ⧸ Z_G(M)` is commutative. -/
theorem quotient_centralizer_mul_comm [(centralizer (M : Set G)).Normal]
    (q r : G ⧸ centralizer (M : Set G)) : q * r = r * q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction r using QuotientGroup.induction_on with
    | H g' =>
      have h1 := map_commutatorElement (QuotientGroup.mk' (centralizer (M : Set G))) g g'
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr
        (commutatorElement_mem_centralizer hAc hM g g')] at h1
      exact commutatorElement_eq_one_iff_commute.mp h1.symm

include hAc hM in
/-- `G ⧸ Z_G(M)` has exponent dividing `|A|`. -/
theorem exponent_quotient_centralizer_dvd [(centralizer (M : Set G)).Normal] :
    Monoid.exponent (G ⧸ centralizer (M : Set G)) ∣ Nat.card A :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun q => by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact pow_card_mem_centralizer hAc hM g

include hAc hM in
/-- `M ⧸ Z_M(G)`, where `Z_M(G) = M ∩ Z(G)`, is commutative. -/
theorem quotient_center_subgroupOf_mul_comm (q r : M ⧸ (center G).subgroupOf M) :
    q * r = r * q := by
  induction q using QuotientGroup.induction_on with
  | H n =>
    induction r using QuotientGroup.induction_on with
    | H n' =>
      have h1 := map_commutatorElement (QuotientGroup.mk' ((center G).subgroupOf M)) n n'
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_subgroupOf.mpr (hAc (hM n n' n'.2)))] at h1
      exact commutatorElement_eq_one_iff_commute.mp h1.symm

include hAc hM in
/-- `M ⧸ Z_M(G)` has exponent dividing `|A|`. -/
theorem exponent_quotient_center_subgroupOf_dvd :
    Monoid.exponent (M ⧸ (center G).subgroupOf M) ∣ Nat.card A :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun q => by
    induction q using QuotientGroup.induction_on with
    | H n =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
        Subgroup.coe_pow]
      exact pow_card_mem_center hAc hM n.2

variable (j : A →* ℂˣ)

/-- The commutator pairing `(g, n) ↦ j ⁅g, n⁆` as a homomorphism `G → Hom(M, ℂˣ)`. -/
def mixedPairingLeft : G →* (M →* ℂˣ) where
  toFun g := j.comp (mixedCommutatorLeft hAc hM g)
  map_one' := MonoidHom.ext fun n => by
    change j (mixedCommutatorRight hAc hM n 1) = 1
    rw [map_one, map_one]
  map_mul' g g' := MonoidHom.ext fun n => by
    change j (mixedCommutatorRight hAc hM n (g * g')) =
      j (mixedCommutatorRight hAc hM n g) * j (mixedCommutatorRight hAc hM n g')
    rw [map_mul, map_mul]

@[simp]
theorem mixedPairingLeft_apply (g : G) (n : M) :
    mixedPairingLeft hAc hM j g n = j (mixedCommutatorLeft hAc hM g n) := rfl

/-- The commutator pairing `(g, n) ↦ j ⁅g, n⁆` as a homomorphism `M → Hom(G, ℂˣ)`. -/
def mixedPairingRight : M →* (G →* ℂˣ) where
  toFun n := j.comp (mixedCommutatorRight hAc hM n)
  map_one' := MonoidHom.ext fun g => by
    change j (mixedCommutatorLeft hAc hM g 1) = 1
    rw [map_one, map_one]
  map_mul' n n' := MonoidHom.ext fun g => by
    change j (mixedCommutatorLeft hAc hM g (n * n')) =
      j (mixedCommutatorLeft hAc hM g n) * j (mixedCommutatorLeft hAc hM g n')
    rw [map_mul, map_mul]

@[simp]
theorem mixedPairingRight_apply (n : M) (g : G) :
    mixedPairingRight hAc hM j n g = j (mixedCommutatorLeft hAc hM g n) := rfl

theorem mixedPairingLeft_eq_one_of_mem {g : G} (hg : g ∈ centralizer (M : Set G)) :
    mixedPairingLeft hAc hM j g = 1 := by
  refine MonoidHom.ext fun n => ?_
  rw [mixedPairingLeft_apply, MonoidHom.one_apply,
    show mixedCommutatorLeft hAc hM g n = 1 from
      Subtype.ext ((Subgroup.mem_centralizer_iff_commutator_eq_one'.mp hg) n n.2), map_one]

theorem mixedPairingRight_eq_one_of_mem {n : M} (hn : (n : G) ∈ center G) :
    mixedPairingRight hAc hM j n = 1 := by
  refine MonoidHom.ext fun g => ?_
  rw [mixedPairingRight_apply, MonoidHom.one_apply,
    show mixedCommutatorLeft hAc hM g n = 1 from
      Subtype.ext (commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hn g)),
    map_one]

variable {j}

/-- For injective `j`, the kernel of `mixedPairingLeft` is `Z_G(M)`. -/
theorem mixedPairingLeft_eq_one_iff (hj : Function.Injective j) (g : G) :
    mixedPairingLeft hAc hM j g = 1 ↔ g ∈ centralizer (M : Set G) := by
  refine ⟨fun h => ?_, mixedPairingLeft_eq_one_of_mem hAc hM j⟩
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
  intro n hn
  have h1 : j (mixedCommutatorLeft hAc hM g ⟨n, hn⟩) = j 1 :=
    (DFunLike.congr_fun h ⟨n, hn⟩).trans (map_one j).symm
  exact congrArg Subtype.val (hj h1)

/-- For injective `j`, the kernel of `mixedPairingRight` is `Z_M(G) = M ∩ Z(G)`. -/
theorem mixedPairingRight_eq_one_iff (hj : Function.Injective j) (n : M) :
    mixedPairingRight hAc hM j n = 1 ↔ (n : G) ∈ center G := by
  refine ⟨fun h => ?_, mixedPairingRight_eq_one_of_mem hAc hM j⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 : j (mixedCommutatorLeft hAc hM g n) = j 1 :=
    (DFunLike.congr_fun h g).trans (map_one j).symm
  exact commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val (hj h1))

variable (j) [(centralizer (M : Set G)).Normal]

/-- The commutator pairing `G ⧸ Z_G(M) → Hom(M ⧸ Z_M(G), ℂˣ)`, `(g, n) ↦ j ⁅g, n⁆`, where
`Z_M(G) = M ∩ Z(G)`. -/
def quotientPairing :
    G ⧸ centralizer (M : Set G) →* (M ⧸ (center G).subgroupOf M →* ℂˣ) :=
  QuotientGroup.lift _
    { toFun := fun g => QuotientGroup.lift _ (mixedPairingLeft hAc hM j g) fun n hn => by
        rw [MonoidHom.mem_ker, mixedPairingLeft_apply,
          show mixedCommutatorLeft hAc hM g n = 1 from Subtype.ext
            (commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hn) g)), map_one]
      map_one' := by
        refine MonoidHom.ext fun q => ?_
        induction q using QuotientGroup.induction_on with
        | H n =>
          change j (mixedCommutatorLeft hAc hM 1 n) = 1
          rw [show mixedCommutatorLeft hAc hM 1 n = 1 from
            Subtype.ext (commutatorElement_one_left _), map_one]
      map_mul' := fun g g' => by
        refine MonoidHom.ext fun q => ?_
        induction q using QuotientGroup.induction_on with
        | H n =>
          change j (mixedCommutatorLeft hAc hM (g * g') n) =
            j (mixedCommutatorLeft hAc hM g n) * j (mixedCommutatorLeft hAc hM g' n)
          rw [← map_mul]
          exact congrArg j (map_mul (mixedCommutatorRight hAc hM n) g g') }
    fun g hg => by
      rw [MonoidHom.mem_ker]
      refine MonoidHom.ext fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H n => exact DFunLike.congr_fun (mixedPairingLeft_eq_one_of_mem hAc hM j hg) n

@[simp]
theorem quotientPairing_mk (g : G) (n : M) :
    quotientPairing hAc hM j (g : G ⧸ centralizer (M : Set G))
      (n : M ⧸ (center G).subgroupOf M) = j (mixedCommutatorLeft hAc hM g n) := rfl

variable {j}

theorem quotientPairing_injective (hj : Function.Injective j) :
    Function.Injective (quotientPairing hAc hM j) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [← mixedPairingLeft_eq_one_iff hAc hM hj]
    exact MonoidHom.ext fun n => DFunLike.congr_fun hq (n : M ⧸ (center G).subgroupOf M)

theorem quotientPairing_flip_injective (hj : Function.Injective j) :
    Function.Injective (quotientPairing hAc hM j).flip := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H n =>
    apply (QuotientGroup.eq_one_iff n).mpr
    rw [Subgroup.mem_subgroupOf, ← mixedPairingRight_eq_one_iff hAc hM hj]
    exact MonoidHom.ext fun g => DFunLike.congr_fun hq (g : G ⧸ centralizer (M : Set G))

/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): if `Z_G(M)` has finite index and `j` is injective, the
commutator pairing identifies `G ⧸ Z_G(M)` with the character group of `M ⧸ Z_M(G)` and
`M ⧸ Z_M(G)` with the character group of `G ⧸ Z_G(M)`. -/
theorem quotientPairing_bijective [(centralizer (M : Set G)).FiniteIndex]
    (hj : Function.Injective j) :
    Function.Bijective (quotientPairing hAc hM j) ∧
      Function.Bijective (quotientPairing hAc hM j).flip :=
  (finite_and_bijective_of_injective _ _ (quotientPairing_injective hAc hM hj)
    (quotientPairing_flip_injective hAc hM hj)).2.2

omit [(centralizer (M : Set G)).Normal] in
include hAc hM in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): `[G : Z_G(M)] = [M : Z_M(G)]`. -/
theorem index_centralizer_eq_relIndex_center [(centralizer (M : Set G)).FiniteIndex]
    (hj : Function.Injective j) :
    (centralizer (M : Set G)).index = (center G).relIndex M := by
  have := normal_centralizer_of_commutator_mem hAc hM
  exact (finite_and_bijective_of_injective _ _ (quotientPairing_injective hAc hM hj)
    (quotientPairing_flip_injective hAc hM hj)).2.1

omit [(centralizer (M : Set G)).Normal] in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): every character of `M` trivial on `Z_M(G)` is
`n ↦ j ⁅g, n⁆` for some `g ∈ G`. -/
theorem exists_mixedPairingLeft_eq [(centralizer (M : Set G)).FiniteIndex]
    (hj : Function.Injective j) (χ : M →* ℂˣ) (hχ : ∀ n : M, (n : G) ∈ center G → χ n = 1) :
    ∃ g : G, mixedPairingLeft hAc hM j g = χ := by
  have := normal_centralizer_of_commutator_mem hAc hM
  obtain ⟨-, -, hb, -⟩ := finite_and_bijective_of_injective _ _
    (quotientPairing_injective hAc hM hj) (quotientPairing_flip_injective hAc hM hj)
  obtain ⟨q, hq⟩ := hb.2 (QuotientGroup.lift _ χ fun n hn =>
    MonoidHom.mem_ker.mpr (hχ n (Subgroup.mem_subgroupOf.mp hn)))
  induction q using QuotientGroup.induction_on with
  | H g =>
    exact ⟨g, MonoidHom.ext fun n => DFunLike.congr_fun hq (n : M ⧸ (center G).subgroupOf M)⟩

omit [(centralizer (M : Set G)).Normal] in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): every character of `G` trivial on `Z_G(M)` is
`g ↦ j ⁅g, n⁆` for some `n ∈ M`. -/
theorem exists_mixedPairingRight_eq [(centralizer (M : Set G)).FiniteIndex]
    (hj : Function.Injective j) (ψ : G →* ℂˣ) (hψ : ∀ g ∈ centralizer (M : Set G), ψ g = 1) :
    ∃ n : M, mixedPairingRight hAc hM j n = ψ := by
  have := normal_centralizer_of_commutator_mem hAc hM
  obtain ⟨-, -, -, hb⟩ := finite_and_bijective_of_injective _ _
    (quotientPairing_injective hAc hM hj) (quotientPairing_flip_injective hAc hM hj)
  obtain ⟨q, hq⟩ := hb.2 (QuotientGroup.lift _ ψ fun g hg => MonoidHom.mem_ker.mpr (hψ g hg))
  induction q using QuotientGroup.induction_on with
  | H n =>
    exact ⟨n, MonoidHom.ext fun g => DFunLike.congr_fun hq (g : G ⧸ centralizer (M : Set G))⟩

omit [(centralizer (M : Set G)).Normal] in
include hAc hM in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): for finite cyclic `A`, every homomorphism `M → A` trivial on
`Z_M(G)` is `n ↦ ⁅g, n⁆` for some `g ∈ G`. -/
theorem exists_commutator_eq_left [IsCyclic A] [Finite A] [(centralizer (M : Set G)).FiniteIndex]
    (φ : M →* A) (hφ : ∀ n : M, (n : G) ∈ center G → φ n = 1) :
    ∃ g : G, ∀ n : M, (φ n : G) = ⁅g, (n : G)⁆ := by
  obtain ⟨j, hj⟩ := exists_injective_units_complex A
  obtain ⟨g, hg⟩ := exists_mixedPairingLeft_eq hAc hM hj (j.comp φ) fun n hn => by
    rw [MonoidHom.comp_apply, hφ n hn, map_one]
  refine ⟨g, fun n => ?_⟩
  have h1 : j (mixedCommutatorLeft hAc hM g n) = j (φ n) := DFunLike.congr_fun hg n
  exact congrArg Subtype.val (hj h1).symm

omit [(centralizer (M : Set G)).Normal] in
include hAc hM in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): for finite cyclic `A`, every homomorphism `G → A` trivial on
`Z_G(M)` is `g ↦ ⁅g, n⁆` for some `n ∈ M`. -/
theorem exists_commutator_eq_right [IsCyclic A] [Finite A] [(centralizer (M : Set G)).FiniteIndex]
    (φ : G →* A) (hφ : ∀ g ∈ centralizer (M : Set G), φ g = 1) :
    ∃ n ∈ M, ∀ g : G, (φ g : G) = ⁅g, n⁆ := by
  obtain ⟨j, hj⟩ := exists_injective_units_complex A
  obtain ⟨n, hn⟩ := exists_mixedPairingRight_eq hAc hM hj (j.comp φ) fun g hg => by
    rw [MonoidHom.comp_apply, hφ g hg, map_one]
  refine ⟨n, n.2, fun g => ?_⟩
  have h1 : j (mixedCommutatorLeft hAc hM g n) = j (φ g) := DFunLike.congr_fun hn g
  exact congrArg Subtype.val (hj h1).symm

omit [(centralizer (M : Set G)).Normal] in
include hAc hM in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): for finite cyclic `A`, `Z_M(G)` has finite index in `M`. -/
theorem finiteIndex_center_subgroupOf [IsCyclic A] [Finite A]
    [(centralizer (M : Set G)).FiniteIndex] : ((center G).subgroupOf M).FiniteIndex := by
  obtain ⟨j, hj⟩ := exists_injective_units_complex A
  refine ⟨?_⟩
  change (center G).relIndex M ≠ 0
  rw [← index_centralizer_eq_relIndex_center hAc hM hj]
  exact FiniteIndex.index_ne_zero

omit [(centralizer (M : Set G)).Normal] in
include hAc hM in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (6): let `A ≤ M` and let `χ` be a character of `M` faithful on
`A`. If `Z_G(M)` has finite index, a character `ψ` of `M` is a `G`-conjugate of `χ` exactly when
it agrees with `χ` on `Z_M(G) = M ∩ Z(G)`. -/
theorem exists_conjCharacter_eq_iff [(centralizer (M : Set G)).FiniteIndex] (hAM : A ≤ M)
    [M.Normal] (χ : M →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAM)))
    (ψ : M →* ℂˣ) :
    (∃ g : G, conjCharacter χ g = ψ) ↔ ∀ n : M, (n : G) ∈ center G → ψ n = χ n := by
  constructor
  · rintro ⟨g, rfl⟩ n hn
    exact conjCharacter_apply_of_mem_center χ g n hn
  · intro hψ
    obtain ⟨g, hg⟩ := exists_mixedPairingLeft_eq hAc hM hχ (ψ * χ⁻¹) fun n hn => by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hψ n hn, mul_inv_cancel]
    refine ⟨g, MonoidHom.ext fun n => ?_⟩
    have h2 : χ (Subgroup.inclusion hAM ⟨⁅g, (n : G)⁆, hM g n n.2⟩) = ψ n * (χ n)⁻¹ :=
      DFunLike.congr_fun hg n
    rw [conjCharacter_apply, conjNormal_eq_inclusion_mul hM hAM, map_mul, h2,
      inv_mul_cancel_right]

end MixedPairing

namespace IsSpecialPair

variable {G : Type u} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
include h

/-- For `M ≤ N`, every commutator `⁅g, n⁆` with `n ∈ M` lies in `A`. -/
theorem commutator_mem_of_le {M : Subgroup G} (hMN : M ≤ N) :
    ∀ g : G, ∀ n ∈ M, ⁅g, n⁆ ∈ A :=
  fun g n hn => h.commutator_mem g n (hMN hn)

/-- For `M ≤ N`, `H ≤ Z_G(M)`, so `Z_G(M)` has finite index. -/
theorem finiteIndex_centralizer {M : Subgroup G} (hMN : M ≤ N) :
    (centralizer (M : Set G)).FiniteIndex := by
  have := h.finiteIndex
  exact Subgroup.finiteIndex_of_le (Subgroup.le_centralizer_iff.mp (hMN.trans h.le_centralizer))

/-- Kaplan–Lapid–Zou, Lemma 3.9 (6): for `A ≤ N' ≤ N` and a character `χ` of `N'` faithful on
`A`, the stabilizer `G_χ` of `χ` under conjugation is `Z_G(N')`. -/
theorem characterStabilizer_eq_centralizer {M : Subgroup G} (hMN : M ≤ N) (hAM : A ≤ M)
    [M.Normal] (χ : M →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAM))) :
    characterStabilizer M χ = centralizer (M : Set G) :=
  Langlands.KazhdanPatterson.characterStabilizer_eq_centralizer (h.commutator_mem_of_le hMN) hAM
    χ hχ

/-- Kaplan–Lapid–Zou, Lemma 3.9 (6): a subgroup `N'` with `A ≤ N' ≤ N` that carries a character
faithful on `A` is abelian. -/
theorem le_centralizer_of_injective {M : Subgroup G} (hMN : M ≤ N) (hAM : A ≤ M) [M.Normal]
    (χ : M →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAM))) :
    M ≤ centralizer (M : Set G) :=
  Langlands.KazhdanPatterson.le_centralizer_of_injective (h.commutator_mem_of_le hMN) hAM χ hχ

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]
include hAc

/-- Kaplan–Lapid–Zou, Lemma 3.9 (4): for `N' ≤ N`, `[G : Z_G(N')] = [N' : Z_{N'}(G)]`. -/
theorem index_centralizer_eq_relIndex_center {M : Subgroup G} (hMN : M ≤ N) :
    (centralizer (M : Set G)).index = (center G).relIndex M := by
  have := h.finiteIndex_centralizer hMN
  obtain ⟨j, hj⟩ := exists_injective_units_complex A
  exact Langlands.KazhdanPatterson.index_centralizer_eq_relIndex_center hAc
    (h.commutator_mem_of_le hMN) hj

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9d), as an equality of orders:
`[G : Z(N)H] = [N : Z_N(G)]`. -/
theorem index_center_sup_eq :
    ((center N).map N.subtype ⊔ H).index = (center G).relIndex N := by
  rw [← h.centralizer_right_eq]
  exact h.index_centralizer_eq_relIndex_center hAc le_rfl

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9e), as equalities of orders:
`[G : NH] = [Z(N) : Z_{Z(N)}(G)] = [N ∩ H : Z_{N ∩ H}(G)]`. -/
theorem index_sup_eq :
    (N ⊔ H).index = (center G).relIndex ((center N).map N.subtype) ∧
      (N ⊔ H).index = (center G).relIndex (H ⊓ N) := by
  constructor
  · rw [← h.centralizer_center_eq]
    exact h.index_centralizer_eq_relIndex_center hAc (Subgroup.map_subtype_le _)
  · rw [← h.centralizer_inf]
    exact h.index_centralizer_eq_relIndex_center hAc inf_le_right

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9f): `Z(N) = Z_N(G) (N ∩ H)`. -/
theorem center_eq : (center N).map N.subtype = (N ⊓ center G) ⊔ (H ⊓ N) := by
  rw [map_subtype_center]
  refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
  · obtain ⟨hzN, hzc⟩ := hz
    have hc : N ⊔ H ≤ centralizer ({z} : Set G) := sup_le
      (fun n hn => Subgroup.mem_centralizer_singleton_iff.mpr (hzc n hn))
      (fun y hy => Subgroup.mem_centralizer_singleton_iff.mpr (h.le_centralizer hzN y hy))
    have := h.finiteIndex_centralizer (inf_le_right : H ⊓ N ≤ N)
    obtain ⟨m, hm, hzm⟩ := exists_commutator_eq_right hAc (h.commutator_mem_of_le inf_le_right)
      (mixedCommutatorRight hAc h.commutator_mem ⟨z, hzN⟩) fun g hg => by
        rw [h.centralizer_inf] at hg
        exact Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp (hc hg)))
    have hzm' : z * m⁻¹ ∈ center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have e : mixedCommutatorLeft hAc h.commutator_mem g ⟨z, hzN⟩ =
          mixedCommutatorLeft hAc h.commutator_mem g ⟨m, hm.2⟩ := Subtype.ext (hzm g)
      have h2 := map_mul (mixedCommutatorLeft hAc h.commutator_mem g) ⟨z, hzN⟩ ⟨m, hm.2⟩⁻¹
      rw [map_inv, ← e, mul_inv_cancel] at h2
      exact commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val h2)
    have := Subgroup.mul_mem_sup
      (Subgroup.mem_inf.mpr ⟨N.mul_mem hzN (N.inv_mem hm.2), hzm'⟩ : z * m⁻¹ ∈ N ⊓ center G) hm
    rwa [inv_mul_cancel_right] at this
  · exact fun x hx => ⟨hx.1, fun n _ => Subgroup.mem_center_iff.mp hx.2 n⟩
  · exact le_inf inf_le_right h.inf_le_centralizer_right

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9g): `Z_G(N) = Z_N(G) H`. -/
theorem centralizer_right_eq_sup_center : centralizer (N : Set G) = (N ⊓ center G) ⊔ H := by
  rw [h.centralizer_right_eq, h.center_eq hAc, sup_assoc,
    sup_eq_right.mpr (inf_le_left : H ⊓ N ≤ H)]

/-- Kaplan–Lapid–Zou, Lemma 3.9 (5), (3.9h): `Z(G) = Z_N(G) Z_H(G)`. -/
theorem center_eq_sup : center G = (N ⊓ center G) ⊔ (H ⊓ center G) := by
  refine le_antisymm (fun z hz => ?_) (sup_le inf_le_right inf_le_right)
  have hz' : z ∈ (N ⊓ center G) ⊔ H := by
    rw [← h.centralizer_right_eq_sup_center hAc]
    exact Subgroup.center_le_centralizer _ hz
  have := h.normal
  obtain ⟨a, ha, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hz'
  have hyc : y ∈ center G := by
    have := (center G).mul_mem ((center G).inv_mem ha.2) hz
    rwa [inv_mul_cancel_left] at this
  exact Subgroup.mul_mem_sup ha ⟨hy, hyc⟩

omit [IsCyclic A] [Finite A] in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (6): let `N' ≤ N` contain `A` and let `χ` be a character of `N'`
faithful on `A`. A character `ψ` of `N'` is a `G`-conjugate of `χ` exactly when it agrees with `χ`
on `Z_{N'}(G)`. -/
theorem exists_conjCharacter_eq_iff {M : Subgroup G} (hMN : M ≤ N) (hAM : A ≤ M) [M.Normal]
    (χ : M →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAM))) (ψ : M →* ℂˣ) :
    (∃ g : G, conjCharacter χ g = ψ) ↔ ∀ n : M, (n : G) ∈ center G → ψ n = χ n := by
  have := h.finiteIndex_centralizer hMN
  exact Langlands.KazhdanPatterson.exists_conjCharacter_eq_iff hAc
    (h.commutator_mem_of_le hMN) hAM χ hχ ψ

omit hAc [IsCyclic A] [Finite A] in
/-- Kaplan–Lapid–Zou, Lemma 3.9 (8): if a subgroup `G'` contains `H` or `N`, then
`(H ∩ G', N ∩ G')` is a special pair in `G'`. -/
theorem subgroupOf {G' : Subgroup G} (hG' : H ≤ G' ∨ N ≤ G') :
    IsSpecialPair (A.subgroupOf G') (H.subgroupOf G') (N.subgroupOf G') := by
  have hHN : H ⊓ N ≤ G' :=
    hG'.elim (fun hH => inf_le_left.trans hH) (fun hN => inf_le_right.trans hN)
  have := h.normal
  have := h.finiteIndex
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := G')
  refine
    { le_left := fun x hx => h.le_left hx
      normal := h.normal.subgroupOf G'
      finiteIndex := inferInstance
      le_right := fun x hx => h.le_right hx
      commutator_mem := fun g n hn => h.commutator_mem g n hn
      le_centralizer := fun n hn y hy => Subtype.ext (h.le_centralizer hn y hy)
      centralizer_inf := ?_ }
  refine le_antisymm (fun x hx => ?_) (sup_le ?_ ?_)
  · have hx' : (x : G) ∈ centralizer ((H ⊓ N : Subgroup G) : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (hx ⟨y, hHN hy⟩ ⟨hy.1, hy.2⟩)
    rw [h.centralizer_inf] at hx'
    obtain ⟨n, hn, y, hy, hny⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
    have hnG : n ∈ G' ∧ y ∈ G' := by
      rcases hG' with hH | hN
      · refine ⟨?_, hH hy⟩
        have : n = x * y⁻¹ := by rw [← hny, mul_inv_cancel_right]
        rw [this]
        exact G'.mul_mem x.2 (G'.inv_mem (hH hy))
      · refine ⟨hN hn, ?_⟩
        have : y = n⁻¹ * x := by rw [← hny, inv_mul_cancel_left]
        rw [this]
        exact G'.mul_mem (G'.inv_mem (hN hn)) x.2
    have : x = ⟨n, hnG.1⟩ * ⟨y, hnG.2⟩ := Subtype.ext hny.symm
    rw [this]
    exact Subgroup.mul_mem_sup hn hy
  · intro n hn y hy
    exact Subtype.ext (h.le_centralizer hn y hy.1)
  · intro y hy z hz
    exact Subtype.ext (h.le_centralizer hz.2 y hy).symm

end IsSpecialPair

end Langlands.KazhdanPatterson
