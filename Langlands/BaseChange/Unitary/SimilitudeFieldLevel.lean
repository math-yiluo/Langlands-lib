import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedGroup
import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist
import Langlands.BaseChange.Unitary.KottwitzFixedPointStatement

/-! # The Kottwitz level of an unramified unitary similitude datum in the field case -/

noncomputable section

set_option autoImplicit false

open Langlands.GroupTheory (LangSurjective)
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section Generic

/-- An integral model with intertwining Frobenius defines a level of any positive degree. -/
def KottwitzLevel.ofIntegralGroupPow {A I : Type*} [Group A] [Group I]
    (σ : MulAut A) (σI : MulAut I) (i : I →* A) (h : ∀ x, σ (i x) = i (σI x)) (l : ℕ)
    (hl : 0 < l) (hlang : LangSurjective σI) (hlangl : LangSurjective (σI ^ l : MulAut I)) :
    KottwitzLevel A where
  σ := σ
  l := l
  l_pos := hl
  KL := i.range
  stable := mem_range_iff_of_intertwining σ σI i h
  lang := langSurjective_restrict_range σ σI i h hlang
  langPow := langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective
    (fun x => Subtype.ext (pow_apply_of_intertwining σ σI i h l x)) hlangl

/-- Lang's equation for an automorphism acting in every coordinate of a product. -/
theorem langSurjective_piCongrRight {ι K : Type*} [Group K] (τ : MulAut K)
    (h : LangSurjective τ) : LangSurjective (MulEquiv.piCongrRight fun _ : ι => τ) := by
  intro y
  choose x hx using fun r => h (y r)
  exact ⟨x, funext hx⟩

theorem mulAut_zpow_apply_eq_self {A : Type*} [Group A] {τ : MulAut A} {x : A} (h : τ x = x)
    (m : ℤ) : (τ ^ m) x = x :=
  (MulAction.stabilizer (MulAut A) x).zpow_mem (show τ ∈ MulAction.stabilizer (MulAut A) x from h) m

theorem mulAut_pow_apply_eq_self {A : Type*} [Group A] {τ : MulAut A} {x : A} (h : τ x = x)
    (m : ℕ) : (τ ^ m) x = x :=
  (MulAction.stabilizer (MulAut A) x).pow_mem (show τ ∈ MulAction.stabilizer (MulAut A) x from h) m

/-- Integer powers of intertwined automorphisms are intertwined. -/
theorem zpow_apply_of_intertwining {A B : Type*} [Group A] [Group B] (f : A →* B)
    (τ : MulAut A) (ρ : MulAut B) (h : ∀ x, f (τ x) = ρ (f x)) (m : ℤ) (x : A) :
    f ((τ ^ m) x) = (ρ ^ m) (f x) := by
  cases m with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact (pow_apply_of_intertwining ρ τ f (fun x => (h x).symm) m x).symm
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    apply (ρ ^ (m + 1)).injective
    rw [pow_apply_of_intertwining ρ τ f (fun x => (h x).symm), MulAut.apply_inv_self,
      MulAut.apply_inv_self]

end Generic

section Antidiagonal

variable {R : Type*} [CommRing R] {n : ℕ}

theorem antidiagonalMatrix_transpose :
    (antidiagonalMatrix : Matrix (Fin n) (Fin n) R).transpose = antidiagonalMatrix := by
  ext i j
  simp only [Matrix.transpose_apply, antidiagonalMatrix, Matrix.of_apply]
  by_cases h : i.rev = j
  · subst h
    simp
  · have h' : j.rev ≠ i := fun h' => h (by rw [← h', Fin.rev_rev])
    simp [h, h']

end Antidiagonal

section IntegralLevel

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- Frobenius of the unitary similitude group of the antidiagonal form on integral points in
split form. -/
abbrev antidiagonalIntegralFrobenius : MulAut (IntegralSimilitudeAmbient F n) :=
  integralSimilitudeFrobenius F n (antidiagonalUnit (Integers F) n)

/-- The antidiagonal form is Hermitian: Frobenius of its transpose is itself. -/
theorem antidiagonalUnit_hermitian :
    (generalLinearArithmeticFrobenius F n (antidiagonalUnit (Integers F) n)).val.transpose =
      (antidiagonalUnit (Integers F) n).val := by
  change ((arithmeticFrobenius F).toRingEquiv.toRingHom.mapMatrix
    (antidiagonalMatrix : Matrix (Fin n) (Fin n) (Integers F))).transpose = antidiagonalMatrix
  rw [mapMatrix_antidiagonalMatrix, antidiagonalMatrix_transpose]

theorem langSurjective_antidiagonalIntegralFrobenius_pow (m : ℕ) (hm : 0 < m) :
    LangSurjective (antidiagonalIntegralFrobenius F n ^ m :
      MulAut (IntegralSimilitudeAmbient F n)) :=
  langSurjective_integralSimilitudeFrobenius_pow F n _ (antidiagonalUnit_hermitian F n) m hm

/-- Integral points of the cyclic product as completed points. -/
def cyclicSimilitudeIntegralMap (k : ℕ) :
    (Fin (k + 1) → IntegralSimilitudeAmbient F n) →*
      (Fin (k + 1) → CompletedSimilitudeAmbient F n) :=
  MonoidHom.compLeft (similitudeIntegralMap F n) (Fin (k + 1))

theorem cyclicShiftAut_cyclicSimilitudeIntegralMap (k : ℕ)
    (x : Fin (k + 1) → IntegralSimilitudeAmbient F n) :
    cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) k (cyclicSimilitudeIntegralMap F n k x) =
      cyclicSimilitudeIntegralMap F n k (cyclicShiftAut (antidiagonalIntegralFrobenius F n) k x) := by
  funext r
  simp only [cyclicSimilitudeIntegralMap, MonoidHom.compLeft_apply]
  induction r using Fin.lastCases with
  | last =>
    simp only [cyclicShiftAut_last, Function.comp_apply]
    exact completedSimilitudeFrobenius_integralMap F n _ (x 0)
  | cast r =>
    simp only [cyclicShiftAut_castSucc, Function.comp_apply]
    rfl

theorem langSurjective_cyclicAntidiagonalIntegralFrobenius (k : ℕ) :
    LangSurjective (cyclicShiftAut (antidiagonalIntegralFrobenius F n) k) := by
  apply langSurjective_cyclicShiftAut
  have h := langSurjective_antidiagonalIntegralFrobenius_pow F n 1 one_pos
  rwa [pow_one] at h

theorem langSurjective_cyclicAntidiagonalIntegralFrobenius_pow (k f : ℕ) (hf : 0 < f) :
    LangSurjective (cyclicShiftAut (antidiagonalIntegralFrobenius F n) k ^ ((k + 1) * f) :
      MulAut (Fin (k + 1) → IntegralSimilitudeAmbient F n)) := by
  rw [cyclicShiftAut_pow_mul]
  exact langSurjective_piCongrRight _ (langSurjective_antidiagonalIntegralFrobenius_pow F n f hf)

end IntegralLevel

namespace UnramifiedSimilitudeDatum.FieldCompletedCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {D : UnramifiedSimilitudeDatum F n}
  (P : D.FieldCompletedCoordinates)

theorem f_pos : 0 < P.f := by
  have h := D.cyclic.pos
  rw [← P.degree_eq] at h
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

/-- The Kottwitz level of the field case: the cyclic product of completed similitude points
with the shifted Frobenius, degree `D.degree`, and the integral points. -/
def level : KottwitzLevel (Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :=
  KottwitzLevel.ofIntegralGroupPow (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k)
    (cyclicShiftAut (antidiagonalIntegralFrobenius F n) P.k) (cyclicSimilitudeIntegralMap F n P.k)
    (cyclicShiftAut_cyclicSimilitudeIntegralMap F n P.k) D.degree D.cyclic.pos
    (langSurjective_cyclicAntidiagonalIntegralFrobenius F n P.k)
    (by
      rw [← P.degree_eq]
      exact langSurjective_cyclicAntidiagonalIntegralFrobenius_pow F n P.k P.f P.f_pos)

theorem level_σ : P.level.σ = cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k := rfl

theorem level_l : P.level.l = D.degree := rfl

theorem level_KL : P.level.KL = (cyclicSimilitudeIntegralMap F n P.k).range := rfl

/-- The twist of the level: `σ^j'` with `j j' ≡ 1` modulo the degree, through Bezout
coefficients of `j` and the degree. -/
def twist : KottwitzTwist P.level.l where
  j := Nat.gcdA P.j D.degree
  a := -(P.j : ℤ)
  b := Nat.gcdB P.j D.degree
  bezout := by
    have h := Nat.gcd_eq_gcd_ab P.j D.degree
    rw [P.coprime.gcd_eq_one, Nat.cast_one] at h
    change Nat.gcdB P.j D.degree * (D.degree : ℤ) - -(P.j : ℤ) * Nat.gcdA P.j D.degree = 1
    linarith

theorem twist_j : P.twist.j = Nat.gcdA P.j D.degree := rfl

theorem action_zpow_twist_j [NeZero n] : D.action ^ ((P.j : ℤ) * P.twist.j) = D.action := by
  have h := Nat.gcd_eq_gcd_ab P.j D.degree
  rw [P.coprime.gcd_eq_one, Nat.cast_one] at h
  have hj : (P.j : ℤ) * P.twist.j = 1 + D.degree * (-Nat.gcdB P.j D.degree) := by
    rw [twist_j]
    linarith
  rw [hj, zpow_add, zpow_one, zpow_mul, zpow_natCast, D.action_period, one_zpow, mul_one]

theorem groupMap_zpow [NeZero n] (m : ℤ) (g : D.upper.G) :
    P.groupMap ((D.action ^ ((P.j : ℤ) * m)) g) = (P.level.σ ^ m) (P.groupMap g) := by
  rw [zpow_mul, zpow_natCast]
  exact zpow_apply_of_intertwining P.groupMap (D.action ^ P.j) P.level.σ P.groupMap_action_pow m g

/-- The action of the generator becomes the twisting power of the shifted Frobenius. -/
theorem groupMap_action [NeZero n] (g : D.upper.G) :
    P.groupMap (D.action g) = (P.level.σ ^ P.twist.j) (P.groupMap g) := by
  rw [← P.groupMap_zpow, P.action_zpow_twist_j]

/-- The group `G_E` of the level is the image of the extended similitudes. -/
theorem mem_GE_iff [NeZero n] (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :
    x ∈ P.level.GE ↔ x ∈ Set.range P.groupMap :=
  (P.mem_range_groupMap_iff x).symm

/-- The group `G` of the level is the image of the base similitudes. -/
theorem mem_G_iff [NeZero n] (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :
    x ∈ P.level.G ↔ x ∈ Set.range (P.groupMap.comp D.baseChange) := by
  constructor
  · intro hx
    change P.level.σ x = x at hx
    have hd : (P.level.σ ^ D.degree) x = x := mulAut_pow_apply_eq_self hx D.degree
    obtain ⟨g, rfl⟩ := (P.mem_range_groupMap_iff x).mpr hd
    have hj : (D.action ^ P.j) g = g := P.groupMap_injective ((P.groupMap_action_pow g).trans hx)
    have ha : D.action g = g := by
      rw [← P.action_zpow_twist_j, zpow_mul, zpow_natCast]
      exact mulAut_zpow_apply_eq_self hj _
    obtain ⟨g', rfl⟩ := (D.action_fixed g).mp ha
    exact ⟨g', rfl⟩
  · rintro ⟨g, rfl⟩
    change P.level.σ (P.groupMap (D.baseChange g)) = P.groupMap (D.baseChange g)
    have hj : (D.action ^ P.j) (D.baseChange g) = D.baseChange g :=
      mulAut_pow_apply_eq_self (D.action_baseChange g) P.j
    exact (P.groupMap_action_pow _).symm.trans (congrArg P.groupMap hj)

end UnramifiedSimilitudeDatum.FieldCompletedCoordinates

end Langlands.BaseChange.Unitary
