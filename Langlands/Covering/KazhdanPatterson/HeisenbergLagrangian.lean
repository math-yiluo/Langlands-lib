import Langlands.Covering.KazhdanPatterson.HeisenbergPairing
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.Finite.AbelianNormalBrauer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.TFAE

/-! # Centralizers, characters and Lagrangian subgroups in groups of Heisenberg type -/

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open Subgroup

universe u

section Embedding

/-- A finite cyclic group has an injective homomorphism into `ℂˣ`. -/
theorem exists_injective_units_complex (A : Type*) [Group A] [IsCyclic A] [Finite A] :
    ∃ j : A →* ℂˣ, Function.Injective j := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e : A ≃* rootsOfUnity (Nat.card A) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card A)).symm
  exact ⟨(rootsOfUnity (Nat.card A) ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

/-- `ℂ` has enough roots of unity for the exponent of a finite group. -/
theorem hasEnoughRootsOfUnity_complex (G : Type*) [Group G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := by
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ) :=
    ⟨by exact_mod_cast (Monoid.exponent_ne_zero_of_finite (G := G))⟩
  infer_instance

end Embedding

variable {N : Type u} [Group N]

/-- Kaplan–Lapid–Zou, §3.2: the pair `(N, A)` is of Heisenberg type. Here `A` is a finite cyclic
subgroup of the centre of `N` containing every commutator, and `N` modulo its centre is finite. -/
structure IsHeisenbergType (A : Subgroup N) : Prop where
  le_center : A ≤ center N
  isCyclic : IsCyclic A
  finite : Finite A
  commutator_mem : ∀ x y : N, ⁅x, y⁆ ∈ A
  finite_quotient : Finite (N ⧸ center N)

theorem IsHeisenbergType.commutatorsCentral {A : Subgroup N} (hN : IsHeisenbergType A) :
    CommutatorsCentral N :=
  fun x y => hN.le_center (hN.commutator_mem x y)

theorem IsHeisenbergType.exists_injective {A : Subgroup N} (hN : IsHeisenbergType A) :
    ∃ j : A →* ℂˣ, Function.Injective j :=
  haveI := hN.isCyclic
  haveI := hN.finite
  exists_injective_units_complex A

/-- With central commutators, the quotient by the centre is a commutative group. -/
abbrev quotientCenterCommGroup (h : CommutatorsCentral N) : CommGroup (N ⧸ center N) :=
  { (inferInstance : Group (N ⧸ center N)) with mul_comm := quotient_center_mul_comm h }

/-- With central commutators, `x⁻¹` has the inverse commutators of `x`. -/
theorem commutatorElement_inv_left_of_central (h : CommutatorsCentral N) (x y : N) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← commutatorElement_mul_left_of_central h, inv_mul_cancel, commutatorElement_one_left]

section Pairing

variable {A : Subgroup N} (hA : ∀ x y : N, ⁅x, y⁆ ∈ A) (h : CommutatorsCentral N)

/-- The homomorphism `y ↦ ⁅x, y⁆` from `N` to a subgroup `A` containing every commutator. -/
def commutatorHom (x : N) : N →* A where
  toFun y := ⟨⁅x, y⁆, hA x y⟩
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' y z := Subtype.ext (commutatorElement_mul_right_of_central h x y z)

@[simp]
theorem coe_commutatorHom (x y : N) : (commutatorHom hA h x y : N) = ⁅x, y⁆ := rfl

/-- `y ↦ ⁅x, y⁆` is trivial exactly when `x` is central. -/
theorem commutatorHom_eq_one_iff (x : N) : commutatorHom hA h x = 1 ↔ x ∈ center N := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx y
    have := congrArg Subtype.val (DFunLike.congr_fun hx y)
    exact (commutatorElement_eq_one_iff_commute.mp this).symm
  · intro hx
    refine MonoidHom.ext fun y => Subtype.ext ?_
    exact commutatorElement_eq_one_iff_commute.mpr (hx y).symm

variable (j : A →* ℂˣ)

/-- The commutator pairing on `N` modulo its centre followed by a character `j` of `A`:
`(x, y) ↦ j ⁅x, y⁆`. -/
def characterPairing : N ⧸ center N →* (N ⧸ center N →* ℂˣ) :=
  QuotientGroup.lift (center N)
    { toFun := fun x => QuotientGroup.lift (center N) (j.comp (commutatorHom hA h x))
        (fun y hy => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
            show commutatorHom hA h x y = 1 from
              Subtype.ext (commutatorElement_eq_one_of_mem_center_right x hy), map_one])
      map_one' := by
        refine MonoidHom.ext fun q => ?_
        induction q using QuotientGroup.induction_on with
        | H y =>
          change j (commutatorHom hA h 1 y) = 1
          rw [show commutatorHom hA h 1 y = 1 from Subtype.ext (commutatorElement_one_left y),
            map_one]
      map_mul' := fun x x' => by
        refine MonoidHom.ext fun q => ?_
        induction q using QuotientGroup.induction_on with
        | H y =>
          change j (commutatorHom hA h (x * x') y) =
            j (commutatorHom hA h x y) * j (commutatorHom hA h x' y)
          rw [← map_mul]
          exact congrArg j (Subtype.ext (commutatorElement_mul_left_of_central h x x' y)) }
    (fun x hx => by
      rw [MonoidHom.mem_ker]
      refine MonoidHom.ext fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H y =>
        change j (commutatorHom hA h x y) = 1
        rw [show commutatorHom hA h x y = 1 from
          Subtype.ext (commutatorElement_eq_one_of_mem_center_left hx y), map_one])

@[simp]
theorem characterPairing_mk (x y : N) :
    characterPairing hA h j (x : N ⧸ center N) (y : N ⧸ center N) = j (commutatorHom hA h x y) :=
  rfl

/-- The pairing is skew-symmetric. -/
theorem characterPairing_swap (q r : N ⧸ center N) :
    characterPairing hA h j q r = (characterPairing hA h j r q)⁻¹ := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    induction r using QuotientGroup.induction_on with
    | H y =>
      rw [characterPairing_mk, characterPairing_mk, ← map_inv]
      exact congrArg j (Subtype.ext (commutatorElement_inv y x).symm)

variable {j}

/-- For injective `j`, the pairing identifies `N ⧸ center N` with a group of characters. -/
theorem characterPairing_injective (hj : Function.Injective j) :
    Function.Injective (characterPairing hA h j) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    apply (QuotientGroup.eq_one_iff x).mpr
    rw [← commutatorHom_eq_one_iff hA h]
    refine MonoidHom.ext fun y => hj ?_
    have := DFunLike.congr_fun hq (y : N ⧸ center N)
    rw [characterPairing_mk] at this
    rw [this, MonoidHom.one_apply, MonoidHom.one_apply, map_one]

/-- For injective `j` and finite `N ⧸ center N`, the pairing is a bijection onto all characters
of `N ⧸ center N`. -/
theorem characterPairing_bijective [Finite (N ⧸ center N)] (hj : Function.Injective j) :
    Function.Bijective (characterPairing hA h j) := by
  let := quotientCenterCommGroup h
  have := hasEnoughRootsOfUnity_complex (N ⧸ center N)
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨characterPairing_injective hA h hj,
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (N ⧸ center N) ℂ).symm⟩

variable (j)

/-- The orthogonal of a subgroup `Y` of `N ⧸ center N` for the pairing. -/
def pairingPerp (Y : Subgroup (N ⧸ center N)) : Subgroup (N ⧸ center N) :=
  (MonoidHom.domRestrictHom Y ℂˣ).ker.comap (characterPairing hA h j)

theorem mem_pairingPerp {Y : Subgroup (N ⧸ center N)} {q : N ⧸ center N} :
    q ∈ pairingPerp hA h j Y ↔ ∀ r ∈ Y, characterPairing hA h j q r = 1 := by
  rw [pairingPerp, Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
    MonoidHom.domRestrict_eq_one_iff]

theorem le_pairingPerp_pairingPerp (Y : Subgroup (N ⧸ center N)) :
    Y ≤ pairingPerp hA h j (pairingPerp hA h j Y) := by
  intro r hr
  rw [mem_pairingPerp]
  intro q hq
  rw [characterPairing_swap, (mem_pairingPerp hA h j).mp hq r hr, inv_one]

variable {j}

theorem card_pairingPerp [Finite (N ⧸ center N)] (hj : Function.Injective j)
    (Y : Subgroup (N ⧸ center N)) : Nat.card (pairingPerp hA h j Y) = Y.index := by
  let := quotientCenterCommGroup h
  have := hasEnoughRootsOfUnity_complex (N ⧸ center N)
  have hker := CommGroup.card_domRestrictHom_ker (M := ℂ) Y
  refine Eq.trans ?_ hker
  exact Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.ofBijective _ (characterPairing_bijective hA h hj)) fun _ => Iff.rfl)

theorem index_pairingPerp [Finite (N ⧸ center N)] (hj : Function.Injective j)
    (Y : Subgroup (N ⧸ center N)) : (pairingPerp hA h j Y).index = Nat.card Y := by
  have h3 := (pairingPerp hA h j Y).card_mul_index
  have h4 := Y.card_mul_index
  rw [card_pairingPerp hA h hj] at h3
  have hY : Y.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hY)
  rw [h3, ← h4, mul_comm]

/-- The double orthogonal of a subgroup is the subgroup itself. -/
theorem pairingPerp_pairingPerp [Finite (N ⧸ center N)] (hj : Function.Injective j)
    (Y : Subgroup (N ⧸ center N)) : pairingPerp hA h j (pairingPerp hA h j Y) = Y := by
  refine (Subgroup.eq_of_le_of_card_ge (le_pairingPerp_pairingPerp hA h j Y) ?_).symm
  rw [card_pairingPerp hA h hj, index_pairingPerp hA h hj]

/-- The centralizer of the preimage of `Y` is the preimage of the orthogonal of `Y`. -/
theorem centralizer_comap_mk (hj : Function.Injective j) (Y : Subgroup (N ⧸ center N)) :
    centralizer ((Y.comap (QuotientGroup.mk' (center N)) : Subgroup N) : Set N) =
      (pairingPerp hA h j Y).comap (QuotientGroup.mk' (center N)) := by
  ext x
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one', Subgroup.mem_comap, mem_pairingPerp]
  constructor
  · intro hx r hr
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (center N) r
    change j (commutatorHom hA h x y) = 1
    rw [show commutatorHom hA h x y = 1 from Subtype.ext (hx y hr), map_one]
  · intro hx y hy
    have h1 : j (commutatorHom hA h x y) = j 1 := (hx (QuotientGroup.mk' _ y) hy).trans (map_one j).symm
    exact congrArg Subtype.val (hj h1)

end Pairing

theorem comap_map_mk_of_center_le {L : Subgroup N} (hL : center N ≤ L) :
    (L.map (QuotientGroup.mk' (center N))).comap (QuotientGroup.mk' (center N)) = L :=
  Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])

section Part3

variable {A : Subgroup N} (hN : IsHeisenbergType A)
include hN

/-- Kaplan–Lapid–Zou, Lemma 3.6 (3), equation (3.7): for a subgroup `L` containing the centre,
`Z_N(Z_N(L)) = L`. -/
theorem centralizer_centralizer_eq {L : Subgroup N} (hL : center N ≤ L) :
    centralizer (centralizer (L : Set N) : Set N) = L := by
  obtain ⟨j, hj⟩ := hN.exists_injective
  have := hN.finite_quotient
  have hLY := comap_map_mk_of_center_le hL
  rw [← hLY, centralizer_comap_mk hN.commutator_mem hN.commutatorsCentral hj,
    centralizer_comap_mk hN.commutator_mem hN.commutatorsCentral hj,
    pairingPerp_pairingPerp hN.commutator_mem hN.commutatorsCentral hj]

/-- Kaplan–Lapid–Zou, Lemma 3.6 (3): for a subgroup `L` containing the centre,
`[L : Z(N)] = [N : Z_N(L)]`. -/
theorem relIndex_center_eq_index_centralizer {L : Subgroup N} (hL : center N ≤ L) :
    (center N).relIndex L = (centralizer (L : Set N)).index := by
  obtain ⟨j, hj⟩ := hN.exists_injective
  have := hN.finite_quotient
  set Y := L.map (QuotientGroup.mk' (center N))
  have hLY : Y.comap (QuotientGroup.mk' (center N)) = L := comap_map_mk_of_center_le hL
  have hsurj := QuotientGroup.mk'_surjective (center N)
  have hc : (centralizer (L : Set N)).index = Nat.card Y := by
    rw [← hLY, centralizer_comap_mk hN.commutator_mem hN.commutatorsCentral hj,
      Subgroup.index_comap_of_surjective _ hsurj,
      index_pairingPerp hN.commutator_mem hN.commutatorsCentral hj]
  have hLi : L.index = Y.index := by
    rw [← Subgroup.index_comap_of_surjective _ hsurj, hLY]
  have hrel := Subgroup.relIndex_mul_index hL
  have hY : Y.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [hc]
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hY)
  rw [← hLi, hrel, hLi, Y.card_mul_index]
  rfl

/-- Kaplan–Lapid–Zou, Lemma 3.6 (3): for a subgroup `L` containing the centre, the homomorphisms
`φ : N → A` trivial on `Z_N(L)` are exactly the maps `y ↦ ⁅x, y⁆` with `x ∈ L`. -/
theorem forall_centralizer_eq_one_iff {L : Subgroup N} (hL : center N ≤ L) (φ : N →* A) :
    (∀ y ∈ centralizer (L : Set N), φ y = 1) ↔ ∃ x ∈ L, ∀ y, (φ y : N) = ⁅x, y⁆ := by
  constructor
  · intro hφ
    obtain ⟨j, hj⟩ := hN.exists_injective
    have := hN.finite_quotient
    have hA := hN.commutator_mem
    have hc := hN.commutatorsCentral
    let ψ : N ⧸ center N →* ℂˣ := QuotientGroup.lift (center N) (j.comp φ) (fun z hz => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        hφ z (Subgroup.center_le_centralizer _ hz), map_one])
    obtain ⟨q, hq⟩ := (characterPairing_bijective hA hc hj).2 ψ
    have hqY : q ∈ L.map (QuotientGroup.mk' (center N)) := by
      rw [← pairingPerp_pairingPerp hA hc hj (L.map (QuotientGroup.mk' (center N))),
        mem_pairingPerp]
      intro r hr
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (center N) r
      have hy : y ∈ centralizer (L : Set N) := by
        rw [← comap_map_mk_of_center_le hL, centralizer_comap_mk hA hc hj]
        exact hr
      rw [hq]
      change j (φ y) = 1
      rw [hφ y hy, map_one]
    obtain ⟨x, hxL, rfl⟩ := Subgroup.mem_map.mp hqY
    refine ⟨x, hxL, fun y => ?_⟩
    have h1 : j (commutatorHom hA hc x y) = j (φ y) := DFunLike.congr_fun hq (y : N ⧸ center N)
    exact congrArg Subtype.val (hj h1).symm
  · rintro ⟨x, hxL, hx⟩ y hy
    apply Subtype.ext
    rw [hx y]
    exact Subgroup.mem_centralizer_iff_commutator_eq_one.mp hy x hxL

/-- Kaplan–Lapid–Zou, Lemma 3.6 (2), surjectivity of `ι`: every homomorphism `N → A` trivial on
the centre is `y ↦ ⁅x, y⁆` for some `x`. -/
theorem exists_commutator_eq_of_center (φ : N →* A) (hφ : ∀ z ∈ center N, φ z = 1) :
    ∃ x : N, ∀ y, (φ y : N) = ⁅x, y⁆ := by
  obtain ⟨x, -, hx⟩ := (forall_centralizer_eq_one_iff hN le_top φ).mp (by
    rw [Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hφ)
  exact ⟨x, hx⟩

end Part3

section Part4

variable {A : Subgroup N} {L : Subgroup N}

/-- A subgroup `L` containing a subgroup `A` is normal if every commutator `⁅x, y⁆` with `y ∈ L`
lies in `A`. -/
theorem normal_of_commutator_mem_le (hA : ∀ x : N, ∀ y ∈ L, ⁅x, y⁆ ∈ A) (hAL : A ≤ L) :
    L.Normal :=
  Subgroup.commutator_top_left_le_iff.mp
    (Subgroup.commutator_le.mpr fun x _ y hy => hAL (hA x y hy))

/-- The conjugate `y ↦ χ (g y g⁻¹)` of a character `χ` of a normal subgroup `L`. It is the
Library's `FiniteRep.AbelianNormalBrauer.conjChar`, `a ↦ ε (g⁻¹ a g)`, taken at `g⁻¹`. -/
def conjCharacter [L.Normal] (χ : L →* ℂˣ) (g : N) : L →* ℂˣ :=
  FiniteRep.AbelianNormalBrauer.conjChar L g⁻¹ χ

@[simp]
theorem conjCharacter_apply [L.Normal] (χ : L →* ℂˣ) (g : N) (y : L) :
    conjCharacter χ g y = χ (MulAut.conjNormal g y) := by
  rw [conjCharacter, FiniteRep.AbelianNormalBrauer.conjChar_apply, inv_inv]

theorem conjCharacter_conjCharacter [L.Normal] (χ : L →* ℂˣ) (g g' : N) :
    conjCharacter (conjCharacter χ g) g' = conjCharacter χ (g * g') := by
  refine MonoidHom.ext fun y => ?_
  simp only [conjCharacter_apply, map_mul, MulAut.mul_apply]

/-- The stabilizer `N_χ` of a character `χ` of a normal subgroup `L` under conjugation: the
stabilizer of `χ` for the Library's action `FiniteRep.AbelianNormalBrauer.charAction L`. -/
def characterStabilizer (L : Subgroup N) [L.Normal] (χ : L →* ℂˣ) : Subgroup N :=
  letI := FiniteRep.AbelianNormalBrauer.charAction L
  MulAction.stabilizer N χ

/-- `g` stabilizes `χ` exactly when `conjCharacter χ g = χ`. The action `charAction L` lets `g`
act by `conjChar L g`, so this is membership of `g⁻¹` in the stabilizer. -/
theorem mem_characterStabilizer [L.Normal] (χ : L →* ℂˣ) (g : N) :
    g ∈ characterStabilizer L χ ↔ conjCharacter χ g = χ := by
  let := FiniteRep.AbelianNormalBrauer.charAction L
  rw [← Subgroup.inv_mem_iff]
  exact MulAction.mem_stabilizer_iff

/-- Conjugation by `g` multiplies `y` by the commutator `⁅g, y⁆`. -/
theorem conjNormal_eq_inclusion_mul (hA : ∀ x : N, ∀ y ∈ L, ⁅x, y⁆ ∈ A) (hAL : A ≤ L)
    [L.Normal] (g : N) (y : L) :
    MulAut.conjNormal g y = Subgroup.inclusion hAL ⟨⁅g, (y : N)⁆, hA g y y.2⟩ * y := by
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inclusion,
    commutatorElement_def]
  group

/-- Kaplan–Lapid–Zou, Lemma 3.6 (4): if `A ≤ L`, every commutator `⁅x, y⁆` with `y ∈ L` lies in
`A`, and `χ` is a character of `L` faithful on `A`, then `N_χ = Z_N(L)`. -/
theorem characterStabilizer_eq_centralizer (hA : ∀ x : N, ∀ y ∈ L, ⁅x, y⁆ ∈ A) (hAL : A ≤ L)
    [L.Normal] (χ : L →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAL))) :
    characterStabilizer L χ = centralizer (L : Set N) := by
  ext g
  rw [mem_characterStabilizer, Subgroup.mem_centralizer_iff_commutator_eq_one']
  constructor
  · intro hg y hy
    have h1 := DFunLike.congr_fun hg ⟨y, hy⟩
    rw [conjCharacter_apply, conjNormal_eq_inclusion_mul hA hAL, map_mul, mul_eq_right] at h1
    have h2 : (⟨⁅g, y⁆, hA g y hy⟩ : A) = 1 :=
      hχ (by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_one]; exact h1.trans (map_one χ).symm)
    exact congrArg Subtype.val h2
  · intro hg
    refine MonoidHom.ext fun y => ?_
    rw [conjCharacter_apply, conjNormal_eq_inclusion_mul hA hAL, map_mul,
      show (⟨⁅g, (y : N)⁆, hA g y y.2⟩ : A) = 1 from Subtype.ext (hg y y.2), map_one, map_one,
      one_mul]

/-- Kaplan–Lapid–Zou, Lemma 3.6 (4): a subgroup carrying such a character is abelian. -/
theorem le_centralizer_of_injective (hA : ∀ x : N, ∀ y ∈ L, ⁅x, y⁆ ∈ A) (hAL : A ≤ L)
    [L.Normal] (χ : L →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAL))) :
    L ≤ centralizer (L : Set N) := by
  rw [← characterStabilizer_eq_centralizer hA hAL χ hχ]
  intro g hg
  rw [mem_characterStabilizer]
  refine MonoidHom.ext fun y => ?_
  have : MulAut.conjNormal g y = ⟨g, hg⟩ * y * (⟨g, hg⟩ : L)⁻¹ :=
    Subtype.ext (by simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv])
  rw [conjCharacter_apply, this, map_mul, map_mul, map_inv, mul_comm (χ ⟨g, hg⟩) (χ y),
    mul_inv_cancel_right]

/-- Kaplan–Lapid–Zou, Lemma 3.6 (5): conjugates of a character agree with it on central
elements. -/
theorem conjCharacter_apply_of_mem_center [L.Normal] (χ : L →* ℂˣ) (g : N) (y : L)
    (hy : (y : N) ∈ center N) : conjCharacter χ g y = χ y := by
  rw [conjCharacter_apply]
  congr 1
  apply Subtype.ext
  change g * y * g⁻¹ = y
  rw [Subgroup.mem_center_iff.mp hy g, mul_inv_cancel_right]

end Part4

section Part5

variable {A : Subgroup N} (hN : IsHeisenbergType A) {L : Subgroup N}
include hN

/-- Kaplan–Lapid–Zou, Lemma 3.6 (5): two conjugates of a character faithful on `A` agree exactly
when the conjugating elements agree modulo `Z_N(L)`. -/
theorem conjCharacter_eq_conjCharacter_iff (hL : center N ≤ L) [L.Normal] (χ : L →* ℂˣ)
    (hχ : Function.Injective (χ.comp (Subgroup.inclusion (hN.le_center.trans hL)))) (g g' : N) :
    conjCharacter χ g = conjCharacter χ g' ↔ g'⁻¹ * g ∈ centralizer (L : Set N) := by
  have hAL := hN.le_center.trans hL
  set ψ := conjCharacter χ g'
  have hψ : Function.Injective (ψ.comp (Subgroup.inclusion hAL)) := by
    have : ψ.comp (Subgroup.inclusion hAL) = χ.comp (Subgroup.inclusion hAL) := by
      refine MonoidHom.ext fun a => ?_
      exact conjCharacter_apply_of_mem_center χ g' _ (hN.le_center a.2)
    rw [this]
    exact hχ
  rw [← characterStabilizer_eq_centralizer (fun x y _ => hN.commutator_mem x y) hAL ψ hψ,
    mem_characterStabilizer, conjCharacter_conjCharacter, mul_inv_cancel_left]

/-- Kaplan–Lapid–Zou, Lemma 3.6 (5): every character of `L` agreeing on the centre with a
character `χ` faithful on `A` is a conjugate of `χ`. -/
theorem exists_conjCharacter_eq (hL : center N ≤ L) [L.Normal] (χ : L →* ℂˣ)
    (hχ : Function.Injective (χ.comp (Subgroup.inclusion (hN.le_center.trans hL))))
    (ψ : L →* ℂˣ) (hψ : ∀ z (hz : z ∈ center N), ψ ⟨z, hL hz⟩ = χ ⟨z, hL hz⟩) :
    ∃ g : N, conjCharacter χ g = ψ := by
  have := hN.finite_quotient
  have hAL := hN.le_center.trans hL
  have hA := hN.commutator_mem
  have hc := hN.commutatorsCentral
  set j : A →* ℂˣ := χ.comp (Subgroup.inclusion hAL)
  obtain ⟨μ, hμ, hμc⟩ := CommutatorTwistModel.exists_extend_character (center N) L
    (fun g h => by simpa only [commutatorElement_def] using hc g h) (ψ * χ⁻¹)
    (fun y hy => by
      change ψ y * (χ y)⁻¹ = 1
      rw [show ψ y = χ y from hψ y hy, mul_inv_cancel])
  obtain ⟨q, hq⟩ := (characterPairing_bijective hA hc hχ).2
    (QuotientGroup.lift (center N) μ fun z hz => hμc z hz)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center N) q
  refine ⟨g, MonoidHom.ext fun y => ?_⟩
  have h2 : μ y = j ⟨⁅g, (y : N)⁆, hA g y⟩ :=
    (DFunLike.congr_fun hq ((y : N) : N ⧸ center N)).symm
  rw [conjCharacter_apply, conjNormal_eq_inclusion_mul (fun x y _ => hA x y) hAL, map_mul]
  change j _ * χ y = ψ y
  rw [← h2, hμ y]
  change ψ y * (χ y)⁻¹ * χ y = ψ y
  rw [inv_mul_cancel_right]

/-- Kaplan–Lapid–Zou, Lemma 3.6 (5): for an abelian subgroup `L` containing the centre, the four
conditions (a) `[L : Z(N)] = [N : L]`, (b) `Z_N(L) = L`, (c) `L` is a maximal abelian subgroup, and
(d) every homomorphism `N → A` trivial on `L` is `y ↦ ⁅x, y⁆` for some `x ∈ L`, are equivalent. -/
theorem tfae_lagrangian (hL : center N ≤ L) (hab : L ≤ centralizer (L : Set N)) :
    List.TFAE [(center N).relIndex L = L.index,
      centralizer (L : Set N) = L,
      ∀ L' : Subgroup N, L' ≤ centralizer (L' : Set N) → L ≤ L' → L' = L,
      ∀ φ : N →* A, (∀ y ∈ L, φ y = 1) → ∃ x ∈ L, ∀ y, (φ y : N) = ⁅x, y⁆] := by
  have := hN.finite_quotient
  have hidx := relIndex_center_eq_index_centralizer hN hL
  have hZ : (center N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hLfin : L.index ≠ 0 := fun h0 => hZ (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hL))
  tfae_have 1 ↔ 2 := by
    rw [hidx]
    constructor
    · intro h
      have h1 := Subgroup.relIndex_mul_index hab
      rw [h] at h1
      have h2 : L.relIndex (centralizer (L : Set N)) = 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hLfin) (h1.trans (one_mul _).symm)
      exact le_antisymm (Subgroup.relIndex_eq_one.mp h2) hab
    · intro h
      rw [h]
  tfae_have 2 → 3 := by
    intro h L' hL' hLL'
    refine le_antisymm ?_ hLL'
    rw [← h]
    intro x hx y hy
    exact hL' hx y (hLL' hy)
  tfae_have 3 → 2 := by
    intro h
    refine le_antisymm (fun g hg => ?_) hab
    have hcomm : (insert g (L : Set N)).Pairwise Commute := by
      intro a ha b hb _
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Commute.refl _
      · exact (hg b hb).symm
      · exact hg a ha
      · exact hab hb a ha
    have hL'comm : closure (insert g (L : Set N)) ≤
        centralizer (closure (insert g (L : Set N)) : Set N) :=
      Subgroup.le_centralizer_iff_isMulCommutative.mpr (Subgroup.isMulCommutative_closure hcomm)
    have hLL' : L ≤ closure (insert g (L : Set N)) :=
      fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem g hx)
    rw [← h _ hL'comm hLL']
    exact Subgroup.subset_closure (Set.mem_insert g _)
  tfae_have 2 → 4 := by
    intro h φ hφ
    exact (forall_centralizer_eq_one_iff hN hL φ).mp (by rw [h]; exact hφ)
  tfae_have 4 → 2 := by
    intro h
    refine le_antisymm (fun g hg => ?_) hab
    have hA := hN.commutator_mem
    have hc := hN.commutatorsCentral
    obtain ⟨x, hxL, hx⟩ := h (commutatorHom hA hc g) (fun y hy => Subtype.ext
      (Subgroup.mem_centralizer_iff_commutator_eq_one'.mp hg y hy))
    have hcen : x⁻¹ * g ∈ center N := by
      rw [← commutatorHom_eq_one_iff hA hc]
      refine MonoidHom.ext fun y => Subtype.ext ?_
      change ⁅x⁻¹ * g, y⁆ = 1
      rw [commutatorElement_mul_left_of_central hc, commutatorElement_inv_left_of_central hc,
        ← hx y, coe_commutatorHom, inv_mul_cancel]
    have := L.mul_mem hxL (hL hcen)
    rwa [mul_inv_cancel_left] at this
  tfae_finish

/-- Kaplan–Lapid–Zou, §3.2: a Lagrangian subgroup of `N` is one equal to its own centralizer
(condition (b) of Lemma 3.6 (5)); it is abelian and contains the centre. -/
def IsLagrangian (L : Subgroup N) : Prop := centralizer (L : Set N) = L

omit hN in
theorem IsLagrangian.center_le {L : Subgroup N} (hL : IsLagrangian L) : center N ≤ L :=
  hL ▸ Subgroup.center_le_centralizer _

omit hN in
theorem IsLagrangian.le_centralizer {L : Subgroup N} (hL : IsLagrangian L) :
    L ≤ centralizer (L : Set N) :=
  hL.symm ▸ le_refl _

/-- Kaplan–Lapid–Zou, §3.2: for a Lagrangian subgroup `L`, `[N : Z(N)] = [N : L]²`. -/
theorem index_center_eq_sq (hLag : IsLagrangian L) : (center N).index = L.index ^ 2 := by
  have h := ((tfae_lagrangian hN hLag.center_le hLag.le_centralizer).out 1 2).mpr hLag
  rw [← Subgroup.relIndex_mul_index hLag.center_le, h, sq]

/-- Kaplan–Lapid–Zou, §3.2: a Lagrangian subgroup exists. -/
theorem exists_isLagrangian : ∃ L : Subgroup N, IsLagrangian L := by
  have := hN.finite_quotient
  have : Finite (Subgroup (N ⧸ center N)) :=
    Finite.of_injective (fun H : Subgroup (N ⧸ center N) => (H : Set (N ⧸ center N)))
      SetLike.coe_injective
  have : Finite (Set.Ici (center N)) :=
    Finite.of_equiv _ (QuotientGroup.comapMk'OrderIso (center N)).toEquiv
  have hs : {L : Subgroup N | center N ≤ L ∧ L ≤ centralizer (L : Set N)}.Finite :=
    (Set.Ici (center N)).toFinite.subset fun L hL => hL.1
  obtain ⟨L, -, hmax⟩ := hs.exists_le_maximal (a := center N)
    ⟨le_rfl, Subgroup.center_le_centralizer _⟩
  refine ⟨L, ((tfae_lagrangian hN hmax.prop.1 hmax.prop.2).out 2 3).mpr ?_⟩
  intro L' hL' hLL'
  exact le_antisymm (hmax.2 ⟨hmax.prop.1.trans hLL', hL'⟩ hLL') hLL'

/-- Kaplan–Lapid–Zou, §3.2: `[N : Z(N)]` is a perfect square. -/
theorem exists_index_center_eq_sq : ∃ k : ℕ, (center N).index = k ^ 2 := by
  obtain ⟨L, hL⟩ := exists_isLagrangian hN
  exact ⟨L.index, index_center_eq_sq hN hL⟩

end Part5

end Langlands.KazhdanPatterson
