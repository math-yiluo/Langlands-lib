import Langlands.LinearAlgebra.SquarefreeOperatorCoordinates
import Langlands.LinearAlgebra.TorsionProductLattice
import Langlands.Galois.Local.SpectralIntegerExtensions
import Langlands.LocalField.FiniteExtension

/-! # Integral scalar coordinates for local torsion operators -/

noncomputable section

universe u

namespace Langlands.LocalField

open LocalGalois LinearAlgebra Module Polynomial ValuativeRel

variable {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {r : ℕ}

private local instance : NontriviallyNormedField K := localNormedField K
private local instance : IsUltrametricDist K := localNormedField_ultrametric K
private local instance : CompleteSpace K := localNormedField_complete K

omit [CharZero K] in
private theorem transport_standard_lattice {W : Type*} [AddCommGroup W] [Module K W]
    [Module (baseIntegers K) W] [IsScalarTower (baseIntegers K) K W]
    (e : (Fin r → K) ≃ₗ[K] W) :
    ∃ M : Submodule (baseIntegers K) W, Submodule.IsLattice K M ∧
      ∀ v, e v ∈ M ↔ ∀ j, valuation K (v j) ≤ 1 := by
  let R := baseIntegers K
  let f : (Fin r → R) →ₗ[R] W :=
    (e.restrictScalars R).toLinearMap.comp
      (LinearMap.pi fun i => (Algebra.linearMap R K).comp (LinearMap.proj i))
  refine ⟨LinearMap.range f, ⟨Submodule.fg_range f, ?_⟩, ?_⟩
  · apply top_unique
    rw [← ((Pi.basisFun K (Fin r)).map e).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : R), ?_⟩
    rw [Basis.map_apply, Pi.basisFun_apply]
    apply congrArg e
    funext j
    change algebraMap R K ((Pi.single i (1 : R) : Fin r → R) j) = _
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  · intro v
    have hmem (z : K) : z ∈ R ↔ valuation K z ≤ 1 := by
      change z ∈ (NormedField.valuation (K := K)).integer ↔ _
      rw [localNormedField_integer]
      rfl
    constructor
    · rintro ⟨w, hw⟩ j
      change e (fun i => (w i : K)) = e v at hw
      rw [← e.injective hw]
      exact (hmem _).mp (w j).property
    · intro hv
      exact ⟨fun i => ⟨v i, (hmem _).mpr (hv i)⟩, rfl⟩

private theorem adapt_coordinates {ι : Type u} [Fintype ι] {L : ι → Type u}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (T : End K (Fin r → K)) (hT : ∀ v, (∀ j, valuation K (v j) ≤ 1) →
      ∀ j, valuation K (T v j) ≤ 1) {m : ℕ} (hm : IsUnit (m : baseIntegers K))
    (x : ∀ i, L i) (hx : Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)))
    (hpow : x ^ m = 1) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i) (he : ∀ v i, e (T v) i = x i • e v i) :
    ∃ (n : ι → ℕ) (_ : ∀ i, 0 < n i) (f : (Fin r → K) ≃ₗ[K] ∀ i, Fin (n i) → L i),
      (∀ v i, f (T v) i = x i • f v i) ∧
      ∀ v, (∀ j, valuation K (v j) ≤ 1) ↔ ∀ i j, f v i j ∈ extensionIntegers K (L i) := by
  let V (i : ι) := Fin (d i) → L i
  let O (i : ι) : Type u := extensionIntegers K (L i)
  obtain ⟨M, hM, hmem⟩ := transport_standard_lattice e
  have hs (w : ∀ i, V i) (hw : w ∈ M) : (fun i => x i • w i) ∈ M := by
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← show e (T v) = _ from funext (he v)]
    exact (hmem _).mpr (hT v ((hmem v).mp hw))
  obtain ⟨b, hb⟩ := torsionProductLattice (R := baseIntegers K) (K := K) (L := L) (V := V)
    O M x hx m hm hpow hs
  let n (i : ι) := finrank (L i) (V i)
  have hn (i : ι) : 0 < n i := by simpa [n, V] using hd i
  let f := e.trans (LinearEquiv.piCongrRight fun i => (b i).equivFun.restrictScalars K)
  refine ⟨n, hn, f, ?_, ?_⟩
  · intro v i
    change (b i).equivFun (e (T v) i) = x i • (b i).equivFun (e v i)
    rw [he, map_smul]
  · intro v
    rw [← hmem, hb]
    apply forall_congr' fun i => forall_congr' fun j => ?_
    exact ⟨by rintro ⟨z, hz⟩; rw [show f v i j = _ from hz.symm]; exact z.property,
      fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- The torsion operator acts by a generating tuple in coordinates taking the standard
lattice exactly onto the product of the standard lattices of the extension fields. -/
def IntegralTorsionCoordinates (K : Type u) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : ℕ) : Prop :=
  ∀ (T : End K (Fin r → K)) (m : ℕ), valuation K (m : K) = 1 → T ^ m = 1 →
    (∀ v, (∀ j, valuation K (v j) ≤ 1) → ∀ j, valuation K (T v j) ≤ 1) →
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra K (L i)) (_ : ∀ i, FiniteDimensional K (L i))
      (d : ι → ℕ) (_ : ∀ i, 0 < d i) (x : ∀ i, L i)
      (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i),
      Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)) ∧ x ^ m = 1 ∧
      (∀ v i, e (T v) i = x i • e v i) ∧
      ∀ v, (∀ j, valuation K (v j) ≤ 1) ↔ ∀ i j, e v i j ∈ extensionIntegers K (L i)

theorem integralTorsionCoordinates : IntegralTorsionCoordinates K r := by
  intro T m hm hp hT
  have hm0 : (m : K) ≠ 0 := fun h => by rw [h, map_zero] at hm; exact zero_ne_one hm
  have hs : Squarefree (minpoly K T) :=
    ((separable_X_pow_sub_C (1 : K) hm0 one_ne_zero).of_dvd
      (minpoly.dvd K T (by simp [hp]))).squarefree
  obtain ⟨ι, _, L, _, _, _, d, hd, x, e, hx, hrel, he⟩ :=
    squarefreeOperatorCoordinates K (Fin r → K) T hs
  have hpow : x ^ m = 1 := by
    have h := (hrel (X ^ m - 1)).mpr (by simp [hp])
    simpa [sub_eq_zero] using h
  have hunit : IsUnit (m : baseIntegers K) := by
    change IsUnit (m : (NormedField.valuation (K := K)).integer)
    rw [localNormedField_integer]
    apply (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr
    rwa [map_natCast]
  obtain ⟨n, hn, f, hf, hmem⟩ := adapt_coordinates T hT hunit x hx hpow d hd e he
  exact ⟨ι, inferInstance, L, inferInstance, inferInstance, inferInstance, n, hn, x, f,
    hx, hpow, hf, hmem⟩

end Langlands.LocalField
