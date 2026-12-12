import Langlands.BaseChange.Unitary.UnitaryCayleyApproximation
import Langlands.Global.SimilitudeLocalNormMultiplier
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Global.Arithmetic.SUnitIdelePowerQuotient

/-! # Simultaneous approximation of similitude multipliers modulo squares -/

noncomputable section

open _root_.Algebra Langlands.Global Langlands.Shimura Langlands.CentralSimple
open Langlands.CentralSimple.UnitaryPoints Langlands.CentralSimple.Landherr
open Langlands.GroupScheme.SU3Root
open Langlands.Global.Arithmetic.SUnitIdelePowerQuotient
open Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

section Squares

variable {L : Type} [Field L]

private abbrev squares (L : Type) [Field L] : Subgroup Lˣ :=
  (powMonoidHom (α := Lˣ) 2).range

private theorem isSquare_of_mem_squares {a : Lˣ} (h : a ∈ squares L) : IsSquare a := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simpa only [powMonoidHom_apply, pow_two] using hx.symm⟩

private def squareClass (μ : Lˣ) : Set L :=
  Units.val '' {z : Lˣ | μ / z ∈ squares L}

private theorem mem_squareClass_self (μ : Lˣ) : (μ : L) ∈ squareClass μ := by
  refine ⟨μ, ?_, rfl⟩
  change μ / μ ∈ squares L
  rw [div_self']
  exact Subgroup.one_mem _

private theorem isOpen_squareClass [TopologicalSpace L] [IsTopologicalDivisionRing L] [T1Space L]
    (h : IsOpen (squares L : Set Lˣ)) (μ : Lˣ) : IsOpen (squareClass μ) := by
  have hc : Continuous (fun a : Lˣ => μ / a) := by
    simp only [div_eq_mul_inv]
    exact continuous_const.mul continuous_inv
  exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (h.preimage hc)

private theorem squareClass_ne_zero {μ : Lˣ} {a : L} (h : a ∈ squareClass μ) : a ≠ 0 := by
  obtain ⟨z, _, rfl⟩ := h
  exact z.ne_zero

private theorem isSquare_div_of_mem_squareClass {μ z : Lˣ} (h : (z : L) ∈ squareClass μ) :
    IsSquare (μ / z) := by
  obtain ⟨u, hu, he⟩ := h
  rw [← Units.ext he]
  exact isSquare_of_mem_squares hu

end Squares

section NormEquation

variable {k P L : Type} [Field k] [Field P] [Algebra k P] [IsQuadraticExtension k P]
    [Algebra.IsSeparable k P] [Field L] [Algebra k L]

private theorem conjugate_scalar (a : Lˣ) :
    conjugateCoefficientUnit k P L (scalarCoefficientUnit k P L a) = scalarCoefficientUnit k P L a := by
  apply Units.ext
  change (Algebra.TensorProduct.map (conjugation k P).toAlgHom (AlgHom.id k L))
    ((1 : P) ⊗ₜ[k] (a : L)) = (1 : P) ⊗ₜ[k] (a : L)
  simp

end NormEquation

section Similitudes

variable {k P A : Type} [Field k] [NumberField k] [Field P] [Algebra k P]
    [IsQuadraticExtension k P] [Algebra.IsSeparable k P]
    [Ring A] [Algebra k A] [Algebra P A] [IsScalarTower k P A] [FiniteDimensional P A]
    [Algebra.IsCentral P A] [IsSimpleRing A]
    (s : AlgebraInvolution k A)
    (hs : ∀ x : P, s (algebraMap P A x) = algebraMap P A (conjugation k P x))

local notation "m" => reducedDegree P A

include hs in
private theorem exists_similitude_of_evenDegree (r : ℕ) (hm : m = 2 * r) (c : kˣ)
    (hc : ∀ w : NumberField.InfinitePlace k, IsSquare (Units.map (algebraMap k w.Completion).toMonoidHom c)) :
    ∃ γ : s.similitudes, s.multiplier γ = c := by
  let τ := asFirstKind s
  let y := Units.map (algebraMap k A).toMonoidHom c
  have hy : τ y = (y : A) := s.apply_algebraMap (c : k)
  have hτ : ∀ x : P, τ (algebraMap P A x) = algebraMap P A (conjugation k P x) := hs
  have hlocal (v : Place k) : ∃ g : (s.baseChange (placeCompletion k v)).similitudes,
      (s.baseChange (placeCompletion k v)).multiplier g =
        Units.map (algebraMap k (placeCompletion k v)).toMonoidHom c := by
    rcases v with w | v
    · obtain ⟨a, ha⟩ := hc w
      refine ⟨(s.baseChange w.Completion).scalarSimilitude a, ?_⟩
      exact (pow_two a).trans ha.symm
    · let K := FiniteCompletion k v
      let a := Units.map (algebraMap k K).toMonoidHom c
      let i := scalarCoefficientUnit k P K
      have hp : (i a ^ r, a) ∈ normMultiplierTarget k P K m := by
        rw [mem_normMultiplierTarget]
        change i a ^ r * conjugateCoefficientUnit k P K (i a ^ r) = i a ^ m
        rw [map_pow, conjugate_scalar, ← pow_add, hm, two_mul]
      obtain ⟨g, hg⟩ := finiteCompletion_normMultiplier_surjective s hs v ⟨_, hp⟩
      exact ⟨g, congrArg (fun z : normMultiplierTarget k P K m => z.val.2) hg⟩
  obtain ⟨x, hx⟩ := numberFieldLandherr k P A τ hτ y hy (fun v => by
    obtain ⟨g, hg⟩ := hlocal v
    refine ⟨g.val.1, ?_⟩
    have he := ((s.baseChange (placeCompletion k v)).mem_similitudes_iff _).mp g.property
    change g.val.2 = _ at hg
    rw [hg] at he
    let K := placeCompletion k v
    change (g.val.1 : K ⊗[k] A) * s.baseChange K g.val.1 =
      algebraMap K (K ⊗[k] A) (algebraMap k K (c : k)) at he
    rw [← IsScalarTower.algebraMap_apply k K (K ⊗[k] A)] at he
    exact ((Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).commutes (c : k)).trans he.symm)
  exact ⟨⟨(x, c), (s.mem_similitudes_iff _).mpr hx.symm⟩, rfl⟩

include hs in
private theorem exists_similitude_even_mem_classes (r : ℕ) (hm : m = 2 * r)
    (S : Finset (FinitePlace k)) (μ : ∀ v : S, (FiniteCompletion k v.val)ˣ) :
    ∃ γ : s.similitudes, ∀ v : S,
      IsSquare (μ v / Units.map (algebraMap k (FiniteCompletion k v.val)).toMonoidHom (s.multiplier γ)) := by
  obtain ⟨a, haF, haI⟩ := AdelicFunctoriality.exists_algebraMap_mem_open S
    (fun v => squareClass (μ v)) (fun v => isOpen_squareClass (isOpen_finite_powers v.val 2 (by decide)) _)
    (fun v => ⟨_, mem_squareClass_self (μ v)⟩)
    (fun _ => squareClass 1) (fun w => isOpen_squareClass (isOpen_infinite_powers w 2 (by decide)) _)
    (fun w => ⟨_, mem_squareClass_self (1 : w.Completionˣ)⟩)
  have ha : a ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace k))
    exact fun h => squareClass_ne_zero (haI w) (by rw [h, map_zero])
  let c : kˣ := Units.mk0 a ha
  have hc (w : NumberField.InfinitePlace k) : IsSquare (Units.map (algebraMap k w.Completion).toMonoidHom c) := by
    have h := (isSquare_div_of_mem_squareClass (z := Units.map (algebraMap k w.Completion).toMonoidHom c)
      (haI w)).inv
    simpa only [one_div, inv_inv] using h
  obtain ⟨γ, hγ⟩ := exists_similitude_of_evenDegree s hs r hm c hc
  refine ⟨γ, fun v => ?_⟩
  rw [hγ]
  exact isSquare_div_of_mem_squareClass (haF v)

include hs in
private theorem exists_quadratic_coordinates_of_oddDegree {L : Type} [Field L] [Algebra k L]
    (r : ℕ) (hm : m = 2 * r + 1) (g : (s.baseChange L).similitudes) :
    ∃ p q : L, p * p - algebraMap k L (skewSq k P) * (q * q) = ((s.baseChange L).multiplier g : L) := by
  let μ := (s.baseChange L).multiplier g
  let z := (normMultiplierMap s hs L g).val.1
  let t := scalarCoefficientUnit k P L μ
  have hpair : z * conjugateCoefficientUnit k P L z = t ^ m :=
    (mem_normMultiplierTarget k P L m _).mp (normMultiplierMap s hs L g).property
  let w := z / t ^ r
  have hw : w * conjugateCoefficientUnit k P L w = t := by
    dsimp only [w]
    rw [map_div, map_pow, conjugate_scalar, div_mul_div_comm, hpair, ← pow_add, hm, two_mul, pow_succ']
    exact mul_div_cancel_right _ _
  obtain ⟨p, q, hpq⟩ := exists_eq_qm k P L (w : P ⊗[k] L)
  have h := congrArg Units.val hw
  change (w : P ⊗[k] L) * tensorConj k P L (w : P ⊗[k] L) = (1 : P) ⊗ₜ[k] (μ : L) at h
  rw [hpq, qm_mul_tensorConj, one_tmul_eq_qm] at h
  exact ⟨p, q, (qm_injective k P L h).1⟩

include hs in
private theorem exists_similitude_odd_mem_classes (r : ℕ) (hm : m = 2 * r + 1)
    (S : Finset (FinitePlace k)) (hS : S.Nonempty)
    (g : ∀ v : S, s.Points (FiniteCompletion k v.val)) :
    ∃ γ : s.similitudes, ∀ v : S, IsSquare
      (AlgebraInvolution.Points.multiplier s (FiniteCompletion k v.val) (g v) /
        Units.map (algebraMap k (FiniteCompletion k v.val)).toMonoidHom (s.multiplier γ)) := by
  let K (v : S) := FiniteCompletion k v.val
  let μ (v : S) := AlgebraInvolution.Points.multiplier s (K v) (g v)
  choose p q hpq using fun v => exists_quadratic_coordinates_of_oddDegree s hs r hm (g v)
  let f (v : S) (a : Fin 2 → K v) :=
    a 0 * a 0 - algebraMap k (K v) (skewSq k P) * (a 1 * a 1)
  let U (v : S) := f v ⁻¹' squareClass (μ v)
  have hU (v : S) : IsOpen (U v) := by
    apply (isOpen_squareClass (isOpen_finite_powers v.val 2 (by decide)) (μ v)).preimage
    exact ((continuous_apply 0).mul (continuous_apply 0)).sub
      (continuous_const.mul ((continuous_apply 1).mul (continuous_apply 1)))
  have hn (v : S) : (U v).Nonempty := by
    refine ⟨![p v, q v], ?_⟩
    change p v * p v - algebraMap k (K v) (skewSq k P) * (q v * q v) ∈ squareClass (μ v)
    exact hpq v ▸ mem_squareClass_self (μ v)
  obtain ⟨a, ha⟩ := exists_finiteCoordinates_mem_open S U hU hn
  let c := a 0 * a 0 - skewSq k P * (a 1 * a 1)
  have hc (v : S) : algebraMap k (K v) c ∈ squareClass (μ v) := by
    have hv := ha v
    change f v (fun i => algebraMap k (K v) (a i)) ∈ squareClass (μ v) at hv
    simpa only [c, f, map_mul, map_sub] using hv
  have hc0 : c ≠ 0 := by
    obtain ⟨v, hv⟩ := hS
    intro h
    exact squareClass_ne_zero (hc ⟨v, hv⟩) (by rw [h, map_zero])
  let e := algebraMap k P (a 0) + algebraMap k P (a 1) * skewRoot k P
  have he : e * conjugation k P e = algebraMap k P c := by
    simp only [e, c, map_add, map_sub, map_mul, AlgEquiv.commutes, conjugation_skewRoot, algebraMap_skewSq]
    ring
  have he0 : e ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact hc0 ((algebraMap k P).injective (by simpa only [map_zero] using he.symm))
  let x := Units.map (algebraMap P A).toMonoidHom (Units.mk0 e he0)
  have hx : (x : A) * s x = algebraMap k A c := by
    change algebraMap P A e * s (algebraMap P A e) = _
    rw [hs, ← map_mul, he, IsScalarTower.algebraMap_apply k P A]
  let γ : s.similitudes := ⟨(x, Units.mk0 c hc0), (s.mem_similitudes_iff _).mpr hx⟩
  exact ⟨γ, fun v => isSquare_div_of_mem_squareClass (hc v)⟩

include hs in
/-- The multiplier squareclasses of a finite family of local similitudes are represented by
one rational similitude. -/
theorem exists_similitude_multiplier_squareClasses (S : Finset (FinitePlace k))
    (g : ∀ v : S, s.Points (FiniteCompletion k v.val)) :
    ∃ γ : s.similitudes, ∀ v : S, IsSquare
      (AlgebraInvolution.Points.multiplier s (FiniteCompletion k v.val) (g v) /
        Units.map (algebraMap k (FiniteCompletion k v.val)).toMonoidHom (s.multiplier γ)) := by
  classical
  by_cases hS : S.Nonempty
  · let r := m / 2
    by_cases hm : m = 2 * r
    · exact exists_similitude_even_mem_classes s hs r hm S (fun v =>
        AlgebraInvolution.Points.multiplier s (FiniteCompletion k v.val) (g v))
    · have hmo : m = 2 * r + 1 := by dsimp [r] at hm ⊢; omega
      exact exists_similitude_odd_mem_classes s hs r hmo S hS g
  · exact ⟨1, fun v => (hS ⟨v.val, v.property⟩).elim⟩

end Similitudes

end Langlands.BaseChange.Unitary
