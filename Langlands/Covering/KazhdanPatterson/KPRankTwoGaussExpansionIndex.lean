import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionAssembly
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerRationalIntersectionProof
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-! # The index of the rational power center in the rational inducing torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Diagonal

theorem diag_injective_ring (R : Type*) [CommRing R] :
    Function.Injective (diagonalMatrixUnits R : (Fin 2 → Rˣ) → _) := by
  intro t t' h
  funext i
  apply Units.ext
  have := congrArg (fun g : GL (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) i i) h
  simpa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val] using this

variable {K : Type u} [Field K] [NumberField K]

/-- The adelic image of a rational diagonal matrix is the diagonal matrix of the principal ideles. -/
theorem rational_diagonalMatrixUnits (t : Fin 2 → Kˣ) :
    AdelicGL.rational K 2 (diagonalMatrixUnits K t) =
      diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K) (fun i => diagonalUnits K (t i)) := by
  apply Units.ext
  ext i j
  simp only [AdelicGL.rational_apply, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
    Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero _

end Diagonal

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)}

include hcoeff hTor in
/-- The first coordinate of a rational point of the inducing torus is an `n`-th power. -/
theorem first_mem_unitsPow (hS : IsPrincipalIdealRing R[K, S])
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) {q : Fin 2 → Kˣ}
    (hq : q ∈ rationalTorus (D₀) S σ₀) : q 0 ∈ unitsPow K n := by
  obtain ⟨b, e, he, hpow⟩ := (kpRankTwoWhittakerRationalIntersection K n (rootsOfUnity n K) (D₀)
    S hS σ₀ (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff
      hTor) q).mp hq
  obtain ⟨c, hcpow⟩ := (kpSUnitPowerDetection K n hζ S hS htame (e 0)).mp hpow
  refine mem_unitsPow.mpr ⟨b 0 * (c : Kˣ), ?_⟩
  rw [he 0, mul_pow, ← Subgroup.coe_pow, hcpow]

omit [NumberField.IsTotallyComplex K] in
include hcoeff hTor in
/-- Membership in the rational power center in terms of the principal ideles. -/
theorem mem_rationalPowerCenter_iff (q : Fin 2 → Kˣ) :
    q ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀ ↔
      (fun i => diagonalUnits K (q i)) ∈ torusScalarPowerSubgroup (U := Ideles K) 0 n 2 := by
  have hp : kpNumberFieldAdelicProjection (D₀) (σ₀ (diagonalMatrixUnits K q)) =
      diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K) (fun i => diagonalUnits K (q i)) := by
    rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
      rational_diagonalMatrixUnits]
  change kpNumberFieldAdelicProjection (D₀) (σ₀ (diagonalMatrixUnits K q)) ∈
    kpPowerCenterImage K 2 n 0 ↔ _
  rw [hp]
  constructor
  · rintro ⟨t', ht', heq⟩
    rw [diag_injective_ring _ heq] at ht'
    exact ht'
  · intro h
    exact ⟨_, h, rfl⟩

omit [NumberField.IsTotallyComplex K] in
include hcoeff hTor in
/-- The rational power center is stable under exchanging the two coordinates. -/
theorem swap_mem_rationalPowerCenter {q : Fin 2 → Kˣ}
    (hq : q ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀) :
    q ∘ Fin.revPerm ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀ := by
  rw [mem_rationalPowerCenter_iff hζ hc ρ hJ s hs hcoeff hTor] at hq ⊢
  obtain ⟨δ, hδ, hg⟩ := hq
  exact ⟨δ, hδ, fun j => hg (Fin.revPerm j)⟩

omit [NumberField.IsTotallyComplex K] in
include hcoeff hTor in
/-- Tuples of `n`-th powers lie in the rational power center. -/
theorem mem_rationalPowerCenter_of_mem_unitsPow {q : Fin 2 → Kˣ} (hq : ∀ i, q i ∈ unitsPow K n) :
    q ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀ :=
  WeilHilbertSymbol.torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus hζ 0 hc ρ hJ s hs
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
    (pi_mem_scalarPiSubgroup hq)

include hcoeff hTor in
/-- Both coordinates of a point of the rational power center are `n`-th powers. -/
theorem mem_unitsPow_of_mem_rationalPowerCenter (hS : IsPrincipalIdealRing R[K, S])
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hle : kpPowerCenterPreimage (D₀) 0 ≤ kpRankTwoWhittakerAdelicTorus (D₀) S)
    {q : Fin 2 → Kˣ} (hq : q ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀) (i : Fin 2) :
    q i ∈ unitsPow K n := by
  have hQ : ∀ q' : Fin 2 → Kˣ, q' ∈ kpRationalPowerCenterTorus (D₀) 0 σ₀ →
      q' ∈ rationalTorus (D₀) S σ₀ := fun q' hq' => hle hq'
  fin_cases i
  · exact first_mem_unitsPow hζ hc ρ hJ s hs hcoeff hTor hS htame (hQ q hq)
  · have h := first_mem_unitsPow hζ hc ρ hJ s hs hcoeff hTor hS htame
      (hQ _ (swap_mem_rationalPowerCenter hζ hc ρ hJ s hs hcoeff hTor hq))
    simpa [Fin.revPerm_apply] using h

section Index

/-- The class of the second coordinate of a rational point of the inducing torus modulo `n`-th
powers. -/
def secondClass : rationalTorus (D₀) S σ₀ →* Kˣ ⧸ unitsPow K n :=
  (QuotientGroup.mk' (unitsPow K n)).comp
    ((Pi.evalMonoidHom (fun _ : Fin 2 => Kˣ) 1).comp (rationalTorus (D₀) S σ₀).subtype)

omit [NumberField.IsTotallyComplex K] [NeZero n] in
/-- The class of an `S`-unit modulo `n`-th powers. -/
def sUnitClass (K : Type u) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (n : ℕ) :
    sUnits K S →* Kˣ ⧸ unitsPow K n :=
  (QuotientGroup.mk' (unitsPow K n)).comp (sUnits K S).subtype

include hcoeff hTor in
theorem ker_secondClass (hS : IsPrincipalIdealRing R[K, S])
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hle : kpPowerCenterPreimage (D₀) 0 ≤ kpRankTwoWhittakerAdelicTorus (D₀) S) :
    (secondClass hζ hc ρ hJ s hs hcoeff hTor (S := S)).ker =
      (kpRationalPowerCenterTorus (D₀) 0 σ₀).subgroupOf (rationalTorus (D₀) S σ₀) := by
  ext ⟨q, hq⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change (QuotientGroup.mk (q 1) : Kˣ ⧸ unitsPow K n) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro h1
    refine mem_rationalPowerCenter_of_mem_unitsPow hζ hc ρ hJ s hs hcoeff hTor fun i => ?_
    fin_cases i
    · exact first_mem_unitsPow hζ hc ρ hJ s hs hcoeff hTor hS htame hq
    · exact h1
  · intro hP
    exact mem_unitsPow_of_mem_rationalPowerCenter hζ hc ρ hJ s hs hcoeff hTor hS htame hle hP 1

omit [NumberField.IsTotallyComplex K] in
include hcoeff hTor in
theorem range_secondClass (hS : IsPrincipalIdealRing R[K, S]) :
    (secondClass hζ hc ρ hJ s hs hcoeff hTor (S := S)).range = (sUnitClass K S n).range := by
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff
    hTor
  ext x
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨b, e, he, -⟩ := (kpRankTwoWhittakerRationalIntersection K n (rootsOfUnity n K) (D₀)
      S hS σ₀ hσ q).mp hq
    refine ⟨e 1, ?_⟩
    change (QuotientGroup.mk (e 1 : Kˣ) : Kˣ ⧸ unitsPow K n) = QuotientGroup.mk (q 1)
    rw [QuotientGroup.eq, he 1, mul_comm (b 1 ^ n), inv_mul_cancel_left]
    exact mem_unitsPow.mpr ⟨b 1, rfl⟩
  · rintro ⟨e, rfl⟩
    have hq : (![1, (e : Kˣ)] : Fin 2 → Kˣ) ∈ rationalTorus (D₀) S σ₀ := by
      refine (kpRankTwoWhittakerRationalIntersection K n (rootsOfUnity n K) (D₀) S hS σ₀ hσ
        _).mpr ⟨fun _ => 1, ![1, e], fun i => ?_, fun v _ => ?_⟩
      · fin_cases i <;> simp
      · simp only [Matrix.cons_val_zero, OneMemClass.coe_one, map_one]
        exact one_mem _
    exact ⟨⟨_, hq⟩, rfl⟩

omit [NumberField.IsTotallyComplex K] [NeZero n] in
/-- The class of a unit of the `S`-integers modulo `n`-th powers. -/
def unitClass (K : Type u) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (n : ℕ) :
    R[K, S]ˣ →* Kˣ ⧸ unitsPow K n :=
  (QuotientGroup.mk' (unitsPow K n)).comp (Units.map (algebraMap R[K, S] K).toMonoidHom)

omit [NumberField.IsTotallyComplex K] [NeZero n] in
theorem range_unitClass : (unitClass K S n).range = (sUnitClass K S n).range := by
  ext x
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K).symm u, ?_⟩
    change (QuotientGroup.mk _ : Kˣ ⧸ unitsPow K n) = QuotientGroup.mk _
    congr 1
    exact Units.ext rfl
  · rintro ⟨e, rfl⟩
    refine ⟨Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K e, ?_⟩
    change (QuotientGroup.mk _ : Kˣ ⧸ unitsPow K n) = QuotientGroup.mk _
    congr 1

omit [NumberField.IsTotallyComplex K] in
include hζ in
/-- The units `Uₙ(𝔄)` are the units of the `S`-integers that are `n`-th powers in `K`. -/
theorem ker_unitClass [NumberField.IsTotallyComplex K] (hS : IsPrincipalIdealRing R[K, S])
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    (unitClass K S n).ker = kpGaussModulusUnits S n := by
  ext u
  rw [MonoidHom.mem_ker]
  change (QuotientGroup.mk (Units.map (algebraMap R[K, S] K).toMonoidHom u) :
    Kˣ ⧸ unitsPow K n) = 1 ↔ Units.map (algebraMap R[K, S] K).toMonoidHom u ∈
      kpGaussLocallyNthPowers S n
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_unitsPow.mp h
    rw [← hc]
    exact KPRankTwoGaussPrime.pow_mem_locallyNthPowers c S n
  · intro h
    obtain ⟨hf, hi⟩ := Subgroup.mem_inf.mp h
    have hb : Units.map (algebraMap R[K, S] K).toMonoidHom u ∈ (S : Set (FinitePlace K)).unit K :=
      ((Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K).symm u).2
    obtain ⟨c, hc⟩ := Langlands.ClassFieldTheory.Global.SUnitPowerDetection.exists_pow_eq_of_mem_localPowers n hζ S hS
      (fun v hv => valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces n v (htame v hv)) _ hb
      (fun w => Subgroup.mem_iInf.mp hi w)
      (fun v hv => Subgroup.mem_iInf.mp hf ⟨v, hv⟩)
    exact mem_unitsPow.mpr ⟨c, hc⟩

omit [NumberField.IsTotallyComplex K] in
/-- The `S`-units have finitely many classes modulo `n`-th powers. -/
theorem index_ker_sUnitClass_ne_zero : (sUnitClass K S n).ker.index ≠ 0 := by
  have hle : (powMonoidHom n : sUnits K S →* sUnits K S).range ≤ (sUnitClass K S n).ker := by
    rintro _ ⟨c, rfl⟩
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk ((c ^ n : sUnits K S) : Kˣ) : Kˣ ⧸ unitsPow K n) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.coe_pow]
    exact mem_unitsPow.mpr ⟨c, rfl⟩
  have hfin : Finite (powMonoidHom n : sUnits K S →* sUnits K S).ker := by
    refine Finite.of_injective (β := rootsOfUnity n K)
      (fun x => ⟨((x : sUnits K S) : Kˣ), ?_⟩) ?_
    · rw [mem_rootsOfUnity, ← Subgroup.coe_pow]
      exact congrArg Subtype.val x.2
    · intro x y h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  have hpow : (powMonoidHom n : sUnits K S →* sUnits K S).range.index ≠ 0 := by
    rw [Langlands.Global.Arithmetic.SUnitIndex.index_pow_range n (NeZero.ne n)]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne n)) Nat.card_pos.ne'
  intro h0
  exact hpow (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))

include hcoeff hTor in
/-- **The index `[Q : P]`.** The rational power center has index `[U : Uₙ(𝔄)]` in the rational
points of the inducing torus. -/
theorem relIndex_rationalPowerCenter (hS : IsPrincipalIdealRing R[K, S])
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hle : kpPowerCenterPreimage (D₀) 0 ≤ kpRankTwoWhittakerAdelicTorus (D₀) S) :
    (kpRationalPowerCenterTorus (D₀) 0 σ₀).relIndex (rationalTorus (D₀) S σ₀) =
        (kpGaussModulusUnits S n).index ∧
      (kpRationalPowerCenterTorus (D₀) 0 σ₀).relIndex (rationalTorus (D₀) S σ₀) ≠ 0 := by
  have h1 : (kpRationalPowerCenterTorus (D₀) 0 σ₀).relIndex (rationalTorus (D₀) S σ₀) =
      Nat.card (sUnitClass K S n).range := by
    rw [Subgroup.relIndex, ← ker_secondClass hζ hc ρ hJ s hs hcoeff hTor hS htame hle,
      Subgroup.index_ker, range_secondClass hζ hc ρ hJ s hs hcoeff hTor hS]
  refine ⟨?_, ?_⟩
  · rw [h1, ← range_unitClass, ← Subgroup.index_ker, ker_unitClass hζ hS htame]
  · rw [h1, ← Subgroup.index_ker]
    exact index_ker_sUnitClass_ne_zero

end Index

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
