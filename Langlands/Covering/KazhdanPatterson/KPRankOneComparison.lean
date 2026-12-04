import Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.KTheory.HilbertPowerQuotient
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Change of inducing data for a simple reflection with trivial root character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Langlands.GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)
open GroupTheory (IsMaximalCommutative)
open Induction (LeftQuotient quotientMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Duality

/-- A complex character vanishing on the kernel of a homomorphism to a finite commutative
    group is the pullback of a character of that group. -/
theorem exists_character_comp_eq_of_ker_le {L G : Type*} [Group L] [CommGroup G] [Finite G]
    (ρ : L →* G) (χ : L →* ℂˣ) (h : ρ.ker ≤ χ.ker) : ∃ c : G →* ℂˣ, ∀ l, χ l = c (ρ l) := by
  have : NeZero (Monoid.exponent G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := G))⟩
  let c₀ : ρ.range →* ℂˣ := (QuotientGroup.lift ρ.ker χ h).comp
    (QuotientGroup.quotientKerEquivRange ρ).symm.toMonoidHom
  obtain ⟨c, hc⟩ := MonoidHom.domRestrict_surjective (M := ℂ) ρ.range c₀
  refine ⟨c, fun l => ?_⟩
  have h1 := DFunLike.congr_fun hc ⟨ρ l, l, rfl⟩
  have h2 : (QuotientGroup.quotientKerEquivRange ρ).symm ⟨ρ l, l, rfl⟩ = (l : L ⧸ ρ.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  change c (ρ l) = QuotientGroup.lift ρ.ker χ h
    ((QuotientGroup.quotientKerEquivRange ρ).symm ⟨ρ l, l, rfl⟩) at h1
  rw [h2, QuotientGroup.lift_mk] at h1
  exact h1.symm

variable {F : Type u} [Field F] {n : ℕ}

/-- If the left kernel of a pairing `Fˣ × Fˣ → μₙ(F)` is `Fˣⁿ` and `Fˣ/Fˣⁿ` is finite, then
    every complex character of `Fˣ/Fˣⁿ` is `ξ ↦ ε(H(x, ξ))` for some `x`, for any faithful
    character `ε` of `μₙ(F)`. -/
theorem exists_pairing_eq_character [Finite (UnitsModPow F n)]
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε) (χ : UnitsModPow F n →* ℂˣ) :
    ∃ x : Fˣ, ∀ ξ : Fˣ, ε (H x ξ) = χ ξ := by
  have : NeZero (Monoid.exponent (UnitsModPow F n) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := UnitsModPow F n))⟩
  let Ψ : UnitsModPow F n → (UnitsModPow F n →* ℂˣ) := fun a =>
    ε.comp (Langlands.KTheory.pairingOnUnitPowerQuotient n H a)
  have hinj : Function.Injective Ψ := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have key : ∀ ξ : Fˣ, H (a⁻¹ * b) ξ = 1 := by
      intro ξ
      have h1 := DFunLike.congr_fun hab (ξ : UnitsModPow F n)
      simp only [Ψ, MonoidHom.comp_apply, Langlands.KTheory.pairingOnUnitPowerQuotient_mk] at h1
      rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, hε h1, inv_mul_cancel]
    obtain ⟨v, hv⟩ := (hrad (a⁻¹ * b)).mp key
    exact QuotientGroup.eq.mpr ⟨v, hv⟩
  have hcard : Nat.card (UnitsModPow F n →* ℂˣ) = Nat.card (UnitsModPow F n) :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (UnitsModPow F n) ℂ
  have : Finite (UnitsModPow F n →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  obtain ⟨a, ha⟩ := ((Nat.bijective_iff_injective_and_card Ψ).mpr ⟨hinj, hcard.symm⟩).2 χ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨x, fun ξ => ?_⟩
  have h1 := DFunLike.congr_fun ha (ξ : UnitsModPow F n)
  simp only [Ψ, MonoidHom.comp_apply, Langlands.KTheory.pairingOnUnitPowerQuotient_mk] at h1
  exact h1

end Duality

section Torus

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

theorem projection_eq_diagonalUnits_torusUnits (y : T̃) :
    projection σ (y : σ.Extension) = diagonalUnits (torusUnits σ y) := by
  rw [← torusDiagonal_torusUnits σ y]
  apply Units.ext
  rw [torusDiagonal, MonoidHom.comp_apply, GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val,
    GeneralLinear.Iwasawa.diagonalUnits_val]

theorem torusUnits_eq_of_projection_eq {y : T̃} {t : Fin (s + 1) → Fˣ}
    (h : projection σ (y : σ.Extension) = diagonalUnits t) : torusUnits σ y = t := by
  have h' := (projection_eq_diagonalUnits_torusUnits σ y).symm.trans h
  funext j
  have hj := congrArg (fun M : GeneralLinear (s + 1) F => (M : Matrix (Fin (s + 1)) (Fin (s + 1)) F) j j) h'
  simp only [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq] at hj
  exact Units.ext hj

include hσ in
/-- Conjugation in the covered torus multiplies by the coefficient given by the commutator
    pairing of the diagonal coordinates. -/
theorem mul_mul_inv_eq_inl_mul (m l : T̃) :
    (m : σ.Extension) * l * (m : σ.Extension)⁻¹ =
      inl σ (torusCommutatorPairing H c (torusUnits σ m) (torusUnits σ l)) * l := by
  have h := CentralTwoCocycle.commutator_of_commute σ (m : σ.Extension) (l : σ.Extension)
    (commute_projection_leviPreimage_singletons σ m l)
  have hm : (m : σ.Extension).right = diagonalUnits (torusUnits σ m) :=
    projection_eq_diagonalUnits_torusUnits σ m
  have hl : (l : σ.Extension).right = diagonalUnits (torusUnits σ l) :=
    projection_eq_diagonalUnits_torusUnits σ l
  rw [hm, hl, hσ, hσ, ← torusCommutatorPairing_apply] at h
  rw [← h, commutatorElement_def]
  group

/-- Conjugation by the covered torus preserves each maximal commutative subgroup. -/
theorem conj_mem_of_isMaximalCommutative {S : Subgroup T̃} (hS : IsMaximalCommutative S) (γ : T̃)
    {m : T̃} (hm : m ∈ S) : γ⁻¹ * m * γ ∈ S := by
  have h : γ⁻¹ * m * γ = ⁅γ⁻¹, m⁆ * m := by
    rw [commutatorElement_def]
    group
  rw [h]
  exact mul_mem (hS.center_le (range_leviCoefficientInclusion_le_center σ
    (commutatorElement_mem_range_leviCoefficientInclusion σ γ⁻¹ m))) hm

/-- The class modulo `n`-th powers of the ratio `t_{i+1}/t_i` of the diagonal coordinates of
    an element of the covered torus in the two positions of the simple root `i`. -/
def kpSimpleRootClass (i : Fin s) : T̃ →* UnitsModPow F n :=
  (QuotientGroup.mk' (unitsPow F n)).comp
    ((Pi.evalMonoidHom (fun _ : Fin (s + 1) => Fˣ) i.succ /
      Pi.evalMonoidHom (fun _ : Fin (s + 1) => Fˣ) i.castSucc).comp (torusUnits σ))

theorem kpSimpleRootClass_apply (i : Fin s) (y : T̃) :
    kpSimpleRootClass σ i y =
      ((torusUnits σ y i.succ / torusUnits σ y i.castSucc : Fˣ) : UnitsModPow F n) := rfl

end Torus

section Pairing

variable {A : Type*} [CommGroup A] {r : ℕ} (c : ℤ)

theorem torusCommutatorPairing_flip {U : Type*} [CommGroup U] (H : U →* U →* A) (t v : Fin r → U) :
    torusCommutatorPairing H c t v = (torusCommutatorPairing H c v t)⁻¹ := by
  rw [torusCommutatorPairing_apply, torusCommutatorPairing_apply, inv_div]

/-- The commutator pairing of the root cocharacter `x ↦ diag(…, x, …, x⁻¹, …)` with a
    diagonal tuple. -/
theorem torusCommutatorPairing_kpRootDiagonal {K : Type*} [Field K] (H : Kˣ →* Kˣ →* A)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (a b : Fin r) (x : Kˣ) (u : Fin r → Kˣ) :
    torusCommutatorPairing H c (kpRootDiagonal a b x) u = H x (u b / u a) := by
  rw [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.mulSingle_apply,
    MonoidHom.mulSingle_apply, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
    torusCommutatorPairing_flip c H _ u, torusCommutatorPairing_flip c H _ u,
    torusCommutatorPairing_mulSingle H hskew, torusCommutatorPairing_mulSingle H hskew,
    hskew x, hskew x, inv_inv, inv_inv, ← map_inv, ← map_mul, ← div_eq_mul_inv,
    div_div_div_cancel_left]

end Pairing

section Lifts

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))

/-- Conjugating by the inverse of a lift of the simple reflection sends the lower power
    lift to the upper one. -/
theorem inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap {g : σ.Extension} {i : Fin s}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (a : F) :
    g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm a * g =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a := by
  have hg' : projection σ g⁻¹ = permutation (s + 1) F (simpleSwap i) := by
    rw [map_inv, hg, ← map_inv, simpleSwap, Equiv.swap_inv]
  have h := conj_kpTransvectionPowerLift_of_permutation σ hg'
    (simpleSwap_castSucc_ne_succ i).symm a
  rw [inv_inv] at h
  rw [h]
  apply kpTransvectionPowerLift_congr
  · exact Equiv.swap_apply_right _ _
  · exact Equiv.swap_apply_left _ _

/-- A lift of a diagonal matrix with equal entries at `i` and `j` commutes with the power
    lifts of the root `(i, j)`. -/
theorem commute_kpTransvectionPowerLift_of_eq {x : σ.Extension} {t : Fin (s + 1) → Fˣ}
    (hx : projection σ x = diagonalUnits t) {i j : Fin (s + 1)} (hij : i ≠ j) (ht : t i = t j)
    (a : F) : Commute x (kpTransvectionPowerLift σ hij a) := by
  have h := conj_kpTransvectionPowerLift_of_diagonal σ hx hij a
  have hval : (t i : F) * a * ((t j)⁻¹ : Fˣ) = a := by
    rw [ht, Units.val_inv_eq_inv_val, mul_comm, ← mul_assoc, inv_mul_cancel₀ (t j).ne_zero,
      one_mul]
  rw [hval] at h
  exact mul_inv_eq_iff_eq_mul.mp h

end Lifts

section Comparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

namespace KPPrincipalSeriesCharacter

theorem mem_weylTwist_subgroup (P : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))}
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F w) (m : T̃) :
    m ∈ (P.weylTwist hg).subgroup ↔ torusPermutationConj σ hg m ∈ P.subgroup := Iff.rfl

theorem weylTwist_character_apply (P : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w) (m : (P.weylTwist hg).subgroup) :
    (P.weylTwist hg).character m = P.character ⟨torusPermutationConj σ hg m, m.property⟩ := rfl

theorem character_center (P : KPPrincipalSeriesCharacter σ D ε) (z : Subgroup.center T̃) :
    P.character ⟨z.val, P.maximal.center_le z.property⟩ = P.centralCharacter z := rfl

end KPPrincipalSeriesCharacter

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- **Equal central characters.** If the root power character of the simple root is trivial,
    the Weyl transport across the simple reflection has the same central character. -/
theorem centralCharacter_weylTwist_simpleSwap (hn : (n : F) ≠ 0)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1) :
    (P.weylTwist hg).centralCharacter = P.centralCharacter := by
  rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
    kpWeylTwist_eq_self_iff σ H c n hA hσ hn hskew hrad hg]
  have hμ : kpCoordinatePowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc =
      kpCoordinatePowerCharacter σ H c n hA hσ P.centralCharacter i.succ := by
    refine MonoidHom.ext fun x => ?_
    have h := DFunLike.congr_fun hχ x
    rw [kpRootPowerCharacter_apply_eq_div, MonoidHom.one_apply, div_eq_one] at h
    exact h
  intro j
  rw [simpleSwap]
  rcases eq_or_ne j i.castSucc with rfl | h1
  · rw [Equiv.swap_apply_left, hμ]
  · rcases eq_or_ne j i.succ with rfl | h2
    · rw [Equiv.swap_apply_right, hμ]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The coset space `L \ S` of `L = S ∩ S'` in `S` is finite. -/
theorem finite_leftQuotient_comap (hn : (n : F) ≠ 0) (P Q : KPPrincipalSeriesCharacter σ D ε) :
    Finite (LeftQuotient (Q.subgroup.comap P.subgroup.subtype)) := by
  have := finite_quotient_center_leviPreimage_singletons σ hn
  have : (Subgroup.center T̃).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hle : (Subgroup.center T̃).comap P.subgroup.subtype ≤ Q.subgroup.comap P.subgroup.subtype :=
    Subgroup.comap_mono Q.maximal.center_le
  have : (Q.subgroup.comap P.subgroup.subtype).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

namespace KPPrincipalSeriesCharacter

/-- Conjugation `l ↦ γ⁻¹ l γ` by an element `γ` of the covered torus, from the intersection
    `S ∩ S'` of two inducing subgroups, viewed inside `S`, into `S'`. -/
def conjToSubgroup (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃) :
    Q.subgroup.comap P.subgroup.subtype →* Q.subgroup where
  toFun l := ⟨γ⁻¹ * l.val.val * γ,
    conj_mem_of_isMaximalCommutative σ Q.maximal γ (m := l.val.val) l.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' l l' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem conjToSubgroup_apply_coe (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃)
    (l : Q.subgroup.comap P.subgroup.subtype) :
    ((P.conjToSubgroup Q γ l : Q.subgroup) : T̃) = γ⁻¹ * l.val.val * γ := rfl

/-- The defect `l ↦ ω_Q(γ⁻¹ l γ) / ω_P(l)` on `S ∩ S'`. It is trivial exactly when
    conjugation by `γ` carries the restriction of `ω_P` to that of `ω_Q`. -/
def conjDefect (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃) :
    Q.subgroup.comap P.subgroup.subtype →* ℂˣ :=
  Q.character.comp (P.conjToSubgroup Q γ) / P.character.comp (Subgroup.subtype _)

theorem conjDefect_apply (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃)
    (l : Q.subgroup.comap P.subgroup.subtype) :
    P.conjDefect Q γ l = Q.character (P.conjToSubgroup Q γ l) / P.character l.val := rfl

/-- The inducing character is genuine: multiplying by a coefficient `a` multiplies its value
    by `ε(a)`. -/
theorem character_eq_coefficient_mul (P : KPPrincipalSeriesCharacter σ D ε) {y z : P.subgroup}
    (a : rootsOfUnity n F)
    (h : ((y : T̃) : σ.Extension) = inl σ a * ((z : T̃) : σ.Extension)) :
    P.character y = ε.val a * P.character z := by
  rw [← P.coefficient a, ← map_mul]
  exact congrArg P.character (Subtype.ext (Subtype.ext h))

include hσ in
/-- Changing the conjugating element by `m` multiplies the defect by the commutator pairing
    of the diagonal coordinates of `m⁻¹` and `l`. -/
theorem conjDefect_mul (P Q : KPPrincipalSeriesCharacter σ D ε) (γ m : T̃)
    (l : Q.subgroup.comap P.subgroup.subtype) :
    P.conjDefect Q (γ * m) l = P.conjDefect Q γ l *
      ε.val (torusCommutatorPairing H c (torusUnits σ m)⁻¹ (torusUnits σ l.val.val)) := by
  have hu : torusUnits σ (γ⁻¹ * l.val.val * γ) = torusUnits σ l.val.val := by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have h := mul_mul_inv_eq_inl_mul σ H c hσ m⁻¹ (γ⁻¹ * l.val.val * γ)
  rw [map_inv, hu] at h
  have hX : (((P.conjToSubgroup Q (γ * m) l : Q.subgroup) : T̃) : σ.Extension) =
      inl σ (torusCommutatorPairing H c (torusUnits σ m)⁻¹ (torusUnits σ l.val.val)) *
        (((P.conjToSubgroup Q γ l : Q.subgroup) : T̃) : σ.Extension) := by
    rw [conjToSubgroup_apply_coe, conjToSubgroup_apply_coe, ← h]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [conjDefect_apply, conjDefect_apply, Q.character_eq_coefficient_mul _ hX, mul_div_assoc,
    mul_comm]

end KPPrincipalSeriesCharacter

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal coordinates of the diagonal lift `γ_x`. -/
theorem torusUnits_kpSimpleResidueTorusLift (hn : (n : F) ≠ 0) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x : Fˣ) :
    torusUnits σ (kpSimpleResidueTorusLift σ hn g i hg x) =
      fun j => if j = i.castSucc then -x⁻¹ else if j = i.succ then x else 1 :=
  torusUnits_eq_of_projection_eq σ (projection_kpSimpleResidueChangeLift σ hn g i x hg)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `γ_1⁻¹ γ_x` has diagonal coordinates `x⁻¹, x` in the simple-root positions. -/
theorem inv_torusUnits_inv_mul_kpSimpleResidueTorusLift (hn : (n : F) ≠ 0) (i : Fin s)
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x : Fˣ) :
    (torusUnits σ ((kpSimpleResidueTorusLift σ hn g i hg 1)⁻¹ *
      kpSimpleResidueTorusLift σ hn g i hg x))⁻¹ = kpRootDiagonal i.castSucc i.succ x := by
  have hab := simpleSwap_castSucc_ne_succ i
  rw [map_mul, map_inv, torusUnits_kpSimpleResidueTorusLift, torusUnits_kpSimpleResidueTorusLift]
  funext j
  rw [kpRootDiagonal_apply hab]
  simp only [Pi.inv_apply, Pi.mul_apply]
  split_ifs <;> simp

include hσ in
/-- The defect of `γ_x` is the defect of `γ_1` times the pairing of `x` with the simple-root
    ratio of the diagonal coordinates. -/
theorem conjDefect_kpSimpleResidueTorusLift (hn : (n : F) ≠ 0) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (P Q : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x : Fˣ)
    (l : Q.subgroup.comap P.subgroup.subtype) :
    P.conjDefect Q (kpSimpleResidueTorusLift σ hn g i hg x) l =
      P.conjDefect Q (kpSimpleResidueTorusLift σ hn g i hg 1) l *
        ε.val (H x (torusUnits σ l.val.val i.succ / torusUnits σ l.val.val i.castSucc)) := by
  have h := KPPrincipalSeriesCharacter.conjDefect_mul H c hσ P Q
    (kpSimpleResidueTorusLift σ hn g i hg 1)
    ((kpSimpleResidueTorusLift σ hn g i hg 1)⁻¹ * kpSimpleResidueTorusLift σ hn g i hg x) l
  rw [mul_inv_cancel_left] at h
  rw [h, inv_torusUnits_inv_mul_kpSimpleResidueTorusLift hn i hg x,
    torusCommutatorPairing_kpRootDiagonal c H hskew]

/-- For `l` in `S ∩ S'` with equal diagonal entries in the two simple-root positions,
    conjugation by `γ_1` carries `ω_P(l)` to `ω_Q(γ_1⁻¹ l γ_1)`. -/
theorem conjDefect_one_eq_one_of_eq (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (l : (P.weylTwist hg).subgroup.comap P.subgroup.subtype)
    (hl : torusUnits σ l.val.val i.castSucc = torusUnits σ l.val.val i.succ) :
    P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg 1) l = 1 := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hγg : kpSimpleResidueChangeLift σ g i 1 * g =
      kpTransvectionPowerLift σ hab.symm ((1 : Fˣ) : F) *
        kpTransvectionPowerLift σ hab (-((1 : Fˣ) : F)⁻¹) *
        kpTransvectionPowerLift σ hab.symm ((1 : Fˣ) : F) := by
    calc kpSimpleResidueChangeLift σ g i 1 * g
        = (g⁻¹ * kpTransvectionPowerLift σ hab ((1 : Fˣ) : F) * g) *
            (g⁻¹ * kpTransvectionPowerLift σ hab.symm (-((1 : Fˣ) : F)⁻¹) * g) *
            (g⁻¹ * kpTransvectionPowerLift σ hab ((1 : Fˣ) : F) * g) := by
          change g⁻¹ * kpTransvectionPowerLift σ hab ((1 : Fˣ) : F) *
            kpTransvectionPowerLift σ hab.symm (-((1 : Fˣ) : F)⁻¹) *
            kpTransvectionPowerLift σ hab ((1 : Fˣ) : F) * g = _
          group
      _ = _ := by
          rw [inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ hg,
            inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap σ hg]
  have hx := projection_eq_diagonalUnits_torusUnits σ l.val.val
  have hc : Commute (l.val.val : σ.Extension) (kpSimpleResidueChangeLift σ g i 1 * g) := by
    rw [hγg]
    exact ((commute_kpTransvectionPowerLift_of_eq σ hx hab.symm hl.symm _).mul_right
      (commute_kpTransvectionPowerLift_of_eq σ hx hab hl _)).mul_right
      (commute_kpTransvectionPowerLift_of_eq σ hx hab.symm hl.symm _)
  rw [KPPrincipalSeriesCharacter.conjDefect_apply, div_eq_one,
    KPPrincipalSeriesCharacter.weylTwist_character_apply]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  change g⁻¹ * ((kpSimpleResidueChangeLift σ g i 1)⁻¹ * (l.val.val : σ.Extension) *
    kpSimpleResidueChangeLift σ g i 1) * g = l.val.val
  calc g⁻¹ * ((kpSimpleResidueChangeLift σ g i 1)⁻¹ * (l.val.val : σ.Extension) *
        kpSimpleResidueChangeLift σ g i 1) * g
      = (kpSimpleResidueChangeLift σ g i 1 * g)⁻¹ *
          ((l.val.val : σ.Extension) * (kpSimpleResidueChangeLift σ g i 1 * g)) := by group
    _ = l.val.val := by rw [hc.eq, inv_mul_cancel_left]

/-- On the kernel of the simple-root class, the defect of `γ_1` is trivial, provided the root
    power character of the simple root is trivial. -/
theorem conjDefect_one_eq_one_of_kpSimpleRootClass (hn : (n : F) ≠ 0)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1)
    (l : (P.weylTwist hg).subgroup.comap P.subgroup.subtype)
    (hl : kpSimpleRootClass σ i l.val.val = 1) :
    P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg 1) l = 1 := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hcc := centralCharacter_weylTwist_simpleSwap H c hA hσ hn hskew hrad P i hg hχ
  rw [kpSimpleRootClass_apply, QuotientGroup.eq_one_iff, mem_unitsPow] at hl
  obtain ⟨v, hv⟩ := hl
  set E : Subgroup.center T̃ := kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i.castSucc v)
    with hE
  let e : (P.weylTwist hg).subgroup.comap P.subgroup.subtype :=
    ⟨⟨E.val, P.maximal.center_le E.property⟩, (P.weylTwist hg).maximal.center_le E.property⟩
  have hDe : P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg 1) e = 1 := by
    have h1 : P.conjToSubgroup (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg 1) e =
        ⟨E.val, (P.weylTwist hg).maximal.center_le E.property⟩ := by
      apply Subtype.ext
      rw [KPPrincipalSeriesCharacter.conjToSubgroup_apply_coe]
      change (kpSimpleResidueTorusLift σ hn g i hg 1)⁻¹ * E.val *
        kpSimpleResidueTorusLift σ hn g i hg 1 = E.val
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp E.property, inv_mul_cancel_left]
    rw [KPPrincipalSeriesCharacter.conjDefect_apply, h1, div_eq_one]
    exact ((P.weylTwist hg).character_center E).trans ((congrArg (fun χ => χ E) hcc).trans
      (P.character_center E).symm)
  have huE : torusUnits σ E.val = Pi.mulSingle i.castSucc v ^ n :=
    torusUnits_eq_of_projection_eq σ (projection_sectionMap σ _)
  have hu : torusUnits σ (l * e).val.val = torusUnits σ l.val.val * torusUnits σ E.val :=
    map_mul (torusUnits σ) l.val.val E.val
  have hl' := conjDefect_one_eq_one_of_eq hn P i hg (l * e) (by
    rw [hu, huE, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne hab.symm, one_pow, mul_one, hv, mul_div_cancel])
  rw [map_mul, hDe, mul_one] at hl'
  exact hl'

/-- **Choice of `x`.** If the root power character of the simple root is trivial, there is
    `x ∈ Fˣ` such that conjugation by `γ_x` carries the restriction of `ω_P` to `S ∩ S'` to
    the restriction of `ω_Q`: `ω_Q(γ_x⁻¹ l γ_x) = ω_P(l)`. This is the condition
    `c(ξ) = ε(x, ξ)` on `x` in Kazhdan–Patterson, p. 65; `x` exists by the perfectness of the
    pairing `H` on `Fˣ/Fˣⁿ`. -/
theorem exists_conjDefect_eq_one (hn : (n : F) ≠ 0)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ = 1) :
    ∃ x : Fˣ, ∀ l,
      P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg x) l = 1 := by
  have : Finite (UnitsModPow F n) :=
    GaloisCohomology.Local.finite_quotient_range_powMonoidHom hn
  obtain ⟨χ, hχc⟩ := exists_character_comp_eq_of_ker_le (G := UnitsModPow F n)
    ((kpSimpleRootClass σ i).comp (P.subgroup.subtype.comp
      (Subgroup.subtype ((P.weylTwist hg).subgroup.comap P.subgroup.subtype))))
    (P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg 1))
    (fun l hl => conjDefect_one_eq_one_of_kpSimpleRootClass H c hA hσ hn hskew hrad P i hg hχ l
      (MonoidHom.mem_ker.mp hl))
  obtain ⟨x, hx⟩ := exists_pairing_eq_character H hrad ε.val ε.property χ⁻¹
  refine ⟨x, fun l => ?_⟩
  rw [conjDefect_kpSimpleResidueTorusLift H c hσ hn hskew, hχc, hx, MonoidHom.inv_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, kpSimpleRootClass_apply]
  exact mul_inv_cancel _

end Comparison

section GenericLevi

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : ClosedSemidirect.Triple G) (Ω : Subgroup T.M) (ω : Ω →* ℂˣ)

/-- Left translation of the scalar value of a function in the normalized induction by an element
    `m` of the Levi: `f(m x)(1) = δ^{1/2}(m) f(x)(m)`. -/
theorem inducedScalar_levi_mul :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := ClosedSemidirect.trivialRadicalCharacter T
    ∀ (f : χ.normalizedInductionFunctor.obj τ) (m : T.M) (x : G),
      (f.val.val ((m : G) * x)).val.val 1 =
        ((NNReal.sqrt (T.modulus m : NNReal) : ℝ) : ℂ) * (f.val.val x).val.val m := by
  intro τ χ f m x
  have h := inducedTorusValue_mul T Ω ω f 1 1 m x
  simp only [OneMemClass.coe_one, one_mul] at h
  rw [h, ClosedSemidirect.Triple.halfModulus_apply]

end GenericLevi

section Operator

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

namespace KPPrincipalSeriesCharacter

/-- The summand `y ↦ ω_P(y)⁻¹ φ(γ⁻¹ y t)` of the finite comparison operator, for `y ∈ S`. -/
def comparisonSummand (P : KPPrincipalSeriesCharacter σ D ε) (γ : T̃) (φ : T̃ → ℂ) (t : T̃)
    (y : P.subgroup) : ℂ :=
  ((P.character y)⁻¹ : ℂˣ) * φ (γ⁻¹ * y * t)

/-- If conjugation by `γ` carries `ω_P` to `ω_Q` on `S ∩ S'` and `φ` is `ω_Q`-covariant, the
    summand is invariant under left translation by `S ∩ S'`. -/
theorem comparisonSummand_mul_left (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃) (hγ : ∀ l, P.conjDefect Q γ l = 1) (φ : T̃ → ℂ)
    (hφ : ∀ (p : Q.subgroup) (x : T̃), φ (p * x) = (Q.character p : ℂ) * φ x) (t : T̃)
    (l : Q.subgroup.comap P.subgroup.subtype) (y : P.subgroup) :
    P.comparisonSummand γ φ t (l.val * y) = P.comparisonSummand γ φ t y := by
  have hl : Q.character (P.conjToSubgroup Q γ l) = P.character l.val :=
    div_eq_one.mp ((P.conjDefect_apply Q γ l).symm.trans (hγ l))
  have harg : γ⁻¹ * ((l.val * y : P.subgroup) : T̃) * t =
      ((P.conjToSubgroup Q γ l : Q.subgroup) : T̃) * (γ⁻¹ * y * t) := by
    rw [conjToSubgroup_apply_coe, Subgroup.coe_mul]
    group
  rw [comparisonSummand, comparisonSummand, harg, hφ, hl, ← mul_assoc, ← Units.val_mul,
    map_mul P.character, mul_inv_rev, inv_mul_cancel_right]

/-- A covariant function for `ω_P` transforms by `ω_P` under left translation by `S`. -/
theorem equivariantFunction_mul (P : KPPrincipalSeriesCharacter σ D ε)
    (φ : Induction.EquivariantFunctions P.subgroup (characterRepresentation P.character))
    (p : P.subgroup) (x : T̃) :
    φ.1 (p * x) = (P.character p : ℂ) * φ.1 x :=
  φ.2 p x

/-- Summands at two representatives of the same coset of `S ∩ S'` agree. -/
theorem comparisonSummand_eq_of_rel (P Q : KPPrincipalSeriesCharacter σ D ε) (γ : T̃)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (φ : T̃ → ℂ)
    (hφ : ∀ (p : Q.subgroup) (x : T̃), φ (p * x) = (Q.character p : ℂ) * φ x) (t : T̃)
    {y y' : P.subgroup} (h : QuotientGroup.rightRel (Q.subgroup.comap P.subgroup.subtype) y y') :
    P.comparisonSummand γ φ t y' = P.comparisonSummand γ φ t y := by
  rw [QuotientGroup.rightRel_apply] at h
  have hy : y' = y' * y⁻¹ * y := by group
  rw [hy]
  exact P.comparisonSummand_mul_left Q γ hγ φ hφ t ⟨_, h⟩ y

/-- Right translation of the summand by `p⁻¹` together with left translation of the point by
    `p` multiplies it by `ω_P(p)`. -/
theorem comparisonSummand_mul_inv (P : KPPrincipalSeriesCharacter σ D ε) (γ : T̃) (φ : T̃ → ℂ)
    (t : T̃) (p y : P.subgroup) :
    P.comparisonSummand γ φ (p * t) (y * p⁻¹) = (P.character p : ℂ) * P.comparisonSummand γ φ t y := by
  have harg : γ⁻¹ * ((y * p⁻¹ : P.subgroup) : T̃) * (p * t) = γ⁻¹ * y * t := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [comparisonSummand, comparisonSummand, harg]
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul]
  ring

/-- The finite sum `Σ_{y ∈ (S ∩ S') \ S} ω_P(y)⁻¹ φ(γ⁻¹ y t)`, over chosen coset
    representatives. -/
def comparisonValue (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (φ : T̃ → ℂ)
    (t : T̃) : ℂ :=
  ∑ q : LeftQuotient (Q.subgroup.comap P.subgroup.subtype), P.comparisonSummand γ φ t q.out

/-- The comparison value may be computed with any coset representatives. -/
theorem comparisonValue_eq_sum (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (φ : T̃ → ℂ)
    (hφ : ∀ (p : Q.subgroup) (x : T̃), φ (p * x) = (Q.character p : ℂ) * φ x) (t : T̃)
    (rep : LeftQuotient (Q.subgroup.comap P.subgroup.subtype) → P.subgroup)
    (hrep : ∀ q, quotientMap _ (rep q) = q) :
    P.comparisonValue Q γ φ t = ∑ q, P.comparisonSummand γ φ t (rep q) := by
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact P.comparisonSummand_eq_of_rel Q γ hγ φ hφ t
    (Quotient.exact ((hrep q).trans (Quotient.out_eq q).symm))

/-- The comparison value is `ω_P`-covariant. -/
theorem comparisonValue_mul (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (φ : T̃ → ℂ)
    (hφ : ∀ (p : Q.subgroup) (x : T̃), φ (p * x) = (Q.character p : ℂ) * φ x) (p : P.subgroup)
    (t : T̃) :
    P.comparisonValue Q γ φ (p * t) = (P.character p : ℂ) * P.comparisonValue Q γ φ t := by
  let L := Q.subgroup.comap P.subgroup.subtype
  let e : LeftQuotient L ≃ LeftQuotient L :=
    { toFun := Induction.quotientRight L p
      invFun := Induction.quotientRight L p⁻¹
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Induction.quotientMap L (x * p * p⁻¹) = Induction.quotientMap L x
        rw [mul_inv_cancel_right]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Induction.quotientMap L (x * p⁻¹ * p) = Induction.quotientMap L x
        rw [inv_mul_cancel_right] }
  have hrep : ∀ q, quotientMap L ((e q).out * p⁻¹) = q := by
    intro q
    change Induction.quotientRight L p⁻¹ (quotientMap L (e q).out) = q
    rw [show quotientMap L (e q).out = e q from Quotient.out_eq (e q)]
    exact e.left_inv q
  rw [P.comparisonValue_eq_sum Q γ hγ φ hφ (p * t) (fun q => (e q).out * p⁻¹) hrep,
    comparisonValue, Finset.mul_sum,
    ← Equiv.sum_comp e (fun q => (P.character p : ℂ) * P.comparisonSummand γ φ t q.out)]
  exact Finset.sum_congr rfl (fun q _ => P.comparisonSummand_mul_inv γ φ t p (e q).out)

theorem comparisonValue_add (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (φ ψ : T̃ → ℂ)
    (t : T̃) :
    P.comparisonValue Q γ (φ + ψ) t = P.comparisonValue Q γ φ t + P.comparisonValue Q γ ψ t := by
  rw [comparisonValue, comparisonValue, comparisonValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [comparisonSummand, comparisonSummand, comparisonSummand, Pi.add_apply, mul_add]

theorem comparisonValue_smul (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (c : ℂ)
    (φ : T̃ → ℂ) (t : T̃) :
    P.comparisonValue Q γ (c • φ) t = c * P.comparisonValue Q γ φ t := by
  rw [comparisonValue, comparisonValue, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [comparisonSummand, comparisonSummand, Pi.smul_apply, smul_eq_mul]
  ring

theorem comparisonValue_mul_right (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (φ : T̃ → ℂ)
    (g t : T̃) :
    P.comparisonValue Q γ (fun x => φ (x * g)) t = P.comparisonValue Q γ φ (t * g) := by
  rw [comparisonValue, comparisonValue]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [comparisonSummand, mul_assoc]

/-- The torus-level comparison operator `Ind_{S'}(ω_Q) → Ind_S(ω_P)`,
    `φ ↦ (t ↦ C Σ_{y ∈ (S ∩ S') \ S} ω_P(y)⁻¹ φ(γ⁻¹ y t))`, on all covariant functions. -/
def comparisonCoind (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (C : ℂ) :
    (Induction.equivariantAction Q.subgroup (characterRepresentation Q.character)).IntertwiningMap
      (Induction.equivariantAction P.subgroup (characterRepresentation P.character)) where
  toFun φ := ⟨fun t => C * P.comparisonValue Q γ φ.1 t, fun p t => by
    change C * P.comparisonValue Q γ φ.1 (p * t) =
      (P.character p : ℂ) * (C * P.comparisonValue Q γ φ.1 t)
    rw [P.comparisonValue_mul Q γ hγ φ.1 (Q.equivariantFunction_mul φ)]
    ring⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext t
    change C * P.comparisonValue Q γ (φ.1 + ψ.1) t =
      C * P.comparisonValue Q γ φ.1 t + C * P.comparisonValue Q γ ψ.1 t
    rw [comparisonValue_add, mul_add]
  map_smul' c φ := by
    apply Subtype.ext
    funext t
    change C * P.comparisonValue Q γ (c • φ.1) t = c * (C * P.comparisonValue Q γ φ.1 t)
    rw [comparisonValue_smul]
    ring
  isIntertwining' g := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext t
    change C * P.comparisonValue Q γ (fun x => φ.1 (x * g)) t =
      C * P.comparisonValue Q γ φ.1 (t * g)
    rw [comparisonValue_mul_right]

/-- The comparison operator `A` between the principal series of `ω_Q` and of `ω_P`: the
    normalized induction of the torus-level comparison operator. -/
def comparisonIntertwiner (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (hn : (n : F) ≠ 0) (hγ : ∀ l, P.conjDefect Q γ l = 1) (C : ℂ) :
    KPPrincipalSeriesIntertwiner hn Q P :=
  letI := D.topology
  SmoothRep.hom ((kpNormalizedInduction σ D hn ε (singletons (s + 1))).map
    (CategoryTheory.ObjectProperty.homMk (SmoothRep.ofHom (smoothMap (P.comparisonCoind Q γ hγ C))) :
      Q.torusRepresentation ⟶ P.torusRepresentation)).hom

/-- The value of the comparison operator at `z` is `C` times the comparison value of the
    torus-level function `f(z)` at `1`. -/
theorem scalarValue_comparisonIntertwiner_eq (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (hn : (n : F) ≠ 0)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (C : ℂ) :
    letI := D.topology
    ∀ (f : (Q.principalSeries hn).obj) (z : σ.Extension),
      P.scalarValue hn (P.comparisonIntertwiner Q γ hn hγ C f) z =
        C * P.comparisonValue Q γ (f.val.val z).val.val 1 := fun _ _ => rfl

/-- Left translation of a scalar value by an element `m` of the covered torus:
    `f(m z)(1) = δ^{1/2}(m) f(z)(m)`. -/
theorem scalarValue_torus_mul (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)
    (f : letI := D.topology; (P.principalSeries hn).obj) (m : T̃) (z : σ.Extension) :
    P.scalarValue hn f (m.val * z) =
      (((kpTorusHalfModulus σ D hn m : NNReal) : ℝ) : ℂ) * (f.val.val z).val.val m := by
  simp only [kpTorusHalfModulus_val]
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact inducedScalar_levi_mul (kpParabolicTriple σ D hn (singletons (s + 1))) P.subgroup
    P.character f m z

/-- **The comparison operator.** For any choice of representatives `rep` of `(S ∩ S') \ S`,
    `A f(z) = C δ^{1/2}(γ) Σ_y (ω_P(y) δ^{1/2}(y))⁻¹ f(γ⁻¹ y z)` on scalar values. -/
theorem scalarValue_comparisonIntertwiner (P Q : KPPrincipalSeriesCharacter σ D ε)
    [Fintype (LeftQuotient (Q.subgroup.comap P.subgroup.subtype))] (γ : T̃) (hn : (n : F) ≠ 0)
    (hγ : ∀ l, P.conjDefect Q γ l = 1) (C : ℂ)
    (rep : LeftQuotient (Q.subgroup.comap P.subgroup.subtype) → P.subgroup)
    (hrep : ∀ y, quotientMap _ (rep y) = y) :
    letI := D.topology
    ∀ (f : (Q.principalSeries hn).obj) (z : σ.Extension),
      P.scalarValue hn (P.comparisonIntertwiner Q γ hn hγ C f) z =
        C * (((kpTorusHalfModulus σ D hn γ : NNReal) : ℝ) : ℂ) *
          ∑ y : LeftQuotient (Q.subgroup.comap P.subgroup.subtype),
            ((P.character (rep y) : ℂ) *
              (((kpTorusHalfModulus σ D hn (rep y).val : NNReal) : ℝ) : ℂ))⁻¹ *
              Q.scalarValue hn f (γ.val⁻¹ * (rep y).val.val * z) := by
  intro f z
  refine (P.scalarValue_comparisonIntertwiner_eq Q γ hn hγ C f z).trans ?_
  refine (congrArg (C * ·) (P.comparisonValue_eq_sum Q γ hγ (f.val.val z).val.val
    (Q.equivariantFunction_mul (f.val.val z).val) 1 rep hrep)).trans ?_
  refine (congrArg (C * ·) ?_).trans (mul_assoc C _ _).symm
  refine (Finset.sum_congr rfl (fun y _ => ?_)).trans (Finset.mul_sum _ _ _).symm
  have hQ : Q.scalarValue hn f (γ.val⁻¹ * (rep y).val.val * z) =
      (((kpTorusHalfModulus σ D hn (γ⁻¹ * (rep y).val) : NNReal) : ℝ) : ℂ) *
        (f.val.val z).val.val (γ⁻¹ * (rep y).val) :=
    Q.scalarValue_torus_mul hn f (γ⁻¹ * (rep y).val) z
  have hm : (((kpTorusHalfModulus σ D hn (γ⁻¹ * (rep y).val) : NNReal) : ℝ) : ℂ) =
      (((kpTorusHalfModulus σ D hn γ : NNReal) : ℝ) : ℂ)⁻¹ *
        (((kpTorusHalfModulus σ D hn (rep y).val : NNReal) : ℝ) : ℂ) := by
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul,
      NNReal.coe_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  have h1 : (((kpTorusHalfModulus σ D hn γ : NNReal) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (kpTorusHalfModulus σ D hn γ).ne_zero
  have h2 : (((kpTorusHalfModulus σ D hn (rep y).val : NNReal) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (kpTorusHalfModulus σ D hn (rep y).val).ne_zero
  have h3 := (P.character (rep y)).ne_zero
  have hs : P.comparisonSummand γ (f.val.val z).val.val 1 (rep y) =
      ((P.character (rep y) : ℂ))⁻¹ * (f.val.val z).val.val (γ⁻¹ * (rep y).val) := by
    simp only [comparisonSummand, mul_one, Units.val_inv_eq_inv_val]
  refine hs.trans ?_
  refine Eq.trans ?_ (congrArg (fun w => (((kpTorusHalfModulus σ D hn γ : NNReal) : ℝ) : ℂ) *
    (((P.character (rep y) : ℂ) *
      (((kpTorusHalfModulus σ D hn (rep y).val : NNReal) : ℝ) : ℂ))⁻¹ * w)) hQ.symm)
  refine Eq.trans ?_ (congrArg (fun w => (((kpTorusHalfModulus σ D hn γ : NNReal) : ℝ) : ℂ) *
    (((P.character (rep y) : ℂ) *
      (((kpTorusHalfModulus σ D hn (rep y).val : NNReal) : ℝ) : ℂ))⁻¹ *
        (w * (f.val.val z).val.val (γ⁻¹ * (rep y).val)))) hm.symm)
  field_simp

end KPPrincipalSeriesCharacter

end Operator

end Langlands.KazhdanPatterson
