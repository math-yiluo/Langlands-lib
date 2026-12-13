import Langlands.LocalField.IntegralTorsionCoordinates
import Langlands.LinearAlgebra.ScalarCoordinateCentralizer
import Langlands.BaseChange.SemisimpleCentralizerHaar
import Langlands.Group.GL.IntegralSubgroup

/-! # Integral coordinates on centralizers of local torsion matrices -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinearGroup LocalGalois LocalField Langlands.LinearAlgebra ValuativeRel Matrix _root_.Polynomial

universe u

private theorem entries_iff_preserves {R : Type*} [Field R] {n : ℕ}
    (O : Subring R) (A : Matrix (Fin n) (Fin n) R) :
    (∀ i j, A i j ∈ O) ↔ ∀ v : Fin n → R, (∀ j, v j ∈ O) → ∀ i, (A *ᵥ v) i ∈ O := by
  constructor
  · intro h v hv i
    change (∑ j, A i j * v j) ∈ O
    exact O.sum_mem fun j _ => O.mul_mem (h i j) (hv j)
  · intro h i j
    have hv (k : Fin n) : (Pi.single j (1 : R) : Fin n → R) k ∈ O := by
      by_cases hk : k = j
      · subst k; simp
      · simp [Pi.single_eq_of_ne hk]
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h _ hv i

private theorem entries_iff_blocks {K : Type*} [Field K] {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] {r : ℕ} {d : ι → ℕ}
    (O : Subring K) (P : ∀ i, Subring (L i))
    (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i)
    (he : ∀ v, (∀ j, v j ∈ O) ↔ ∀ i j, e v i j ∈ P i)
    (A : GeneralLinear r K) (B : ∀ i, GeneralLinear (d i) (L i))
    (h : ∀ v i, e (A.val *ᵥ v) i = (B i).val *ᵥ e v i) :
    (∀ j k, A.val j k ∈ O) ↔ ∀ i j k, (B i).val j k ∈ P i := by
  classical
  rw [entries_iff_preserves]
  constructor
  · intro ha i
    rw [entries_iff_preserves]
    intro w hw j
    let v := e.symm (Pi.single i w)
    have hv : ∀ k, v k ∈ O := by
      rw [he]
      intro b k
      by_cases hb : b = i
      · subst b; simpa [v] using hw k
      · simp [v, Pi.single_eq_of_ne hb]
    have hb := (he _).mp (ha v hv) i j
    rw [h] at hb
    simpa [v] using hb
  · intro hb v hv
    rw [he]
    intro i j
    rw [h]
    exact (entries_iff_preserves _ _).mp (hb i) _ ((he v).mp hv i) j

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {r : ℕ}

private theorem action_on_units (T : GeneralLinear r K)
    {ι : Type u} [Fintype ι] {L : ι → Type u} [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsModuleTopology K (L i)]
    {d : ι → ℕ} (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i)
    (g : Subalgebra.centralizer K {T.val} ≃ₐ[K] Langlands.Algebra.MatrixProduct L d)
    (hg : ∀ (B : Subalgebra.centralizer K {T.val}) v i, e (B.val *ᵥ v) i = g B i *ᵥ e v i)
    (b : glCentralizer T) (v : Fin r → K) (i : ι) :
    e (b.val.val *ᵥ v) i = (glCentralizerMatrixProductEquiv T g b i).val *ᵥ e v i := by
  let c := (MulEquiv.subgroupCongr (glCentralizer_eq_centralizer T)) b
  let a := (CentralSimple.elementCentralizerUnits (F := K) T).symm c
  exact hg a.val v i

private local instance : NontriviallyNormedField K := localNormedField K
private local instance : IsUltrametricDist K := localNormedField_ultrametric K
private local instance : CompleteSpace K := localNormedField_complete K

private theorem extension_integer (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    letI := FiniteExtension.valuativeRel K L
    ∀ x : L, x ∈ extensionIntegers K L ↔ x ∈ (valuation L).integer := by
  let := FiniteExtension.valuativeRel K L
  let : (spectralValuation K L).Compatible := Valuation.Compatible.ofValuation _
  intro x
  change spectralValuation K L x ≤ 1 ↔ valuation L x ≤ 1
  rw [← map_one (spectralValuation K L), ← map_one (valuation L),
    ← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le]

private theorem extension_valuation (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    letI := FiniteExtension.valuativeRel K L
    (valuation K).HasExtension (valuation L) := by
  let := FiniteExtension.valuativeRel K L
  constructor
  intro x y
  change valuation K x ≤ valuation K y ↔ valuation L (algebraMap K L x) ≤ valuation L (algebraMap K L y)
  rw [← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le,
    FiniteExtension.algebraMap_vle_iff K L]

/-- Integral torsion of order invertible in the base has a product centralizer over
finite local extensions, compatibly with the action and integral subgroups. -/
def IntegralTorsionCentralizer (K : Type u) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : ℕ) : Prop :=
  ∀ (T : GeneralLinear r K) (m : ℕ), valuation K (m : K) = 1 → T ^ m = 1 →
    T ∈ integralSubgroup (Fin r) (valuation K).integer →
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra K (L i)) (_ : ∀ i, FiniteDimensional K (L i))
      (_ : ∀ i, TopologicalSpace (L i)) (_ : ∀ i, ValuativeRel (L i))
      (_ : ∀ i, IsNonarchimedeanLocalField (L i))
      (_ : ∀ i, (valuation K).HasExtension (valuation (L i)))
      (d : ι → ℕ) (_ : ∀ i, 0 < d i) (x : ∀ i, L i)
      (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i)
      (f : glCentralizer T ≃ₜ* (∀ i, GeneralLinear (d i) (L i))),
      Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)) ∧ x ^ m = 1 ∧
      (∀ v i, e (T.val *ᵥ v) i = x i • e v i) ∧
      (∀ v, (∀ j, valuation K (v j) ≤ 1) ↔ ∀ i j, valuation (L i) (e v i j) ≤ 1) ∧
      (∀ (b : glCentralizer T) v i, e (b.val.val *ᵥ v) i = (f b i).val *ᵥ e v i) ∧
      ∀ b : glCentralizer T, b.val ∈ integralSubgroup (Fin r) (valuation K).integer ↔
        ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer

set_option maxHeartbeats 800000 in
theorem integralTorsionCentralizer [CharZero K] : IntegralTorsionCentralizer K r := by
  intro T m hm hp hT
  have hpow : (Matrix.toLinAlgEquiv' T.val) ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hp, Units.val_one, map_one]
  have hstab := (entries_iff_preserves (valuation K).integer T.val).mp
    ((mem_integralSubgroup _ _ T).mp hT).1
  obtain ⟨ι, _, L, _, _, _, d, hd, x, e, hx, hxm, he, hl⟩ :=
    integralTorsionCoordinates (K := K) (r := r) _ m hm hpow hstab
  obtain ⟨g, hg⟩ := scalarCoordinateCentralizer (d := d) T.val x e hx he
  let : ∀ i, NontriviallyNormedField (L i) := fun i => FiniteExtension.normedField K (L i)
  let : ∀ i, NormedAlgebra K (L i) := fun i => FiniteExtension.normedAlgebra K (L i)
  let : ∀ i, ValuativeRel (L i) := fun i => FiniteExtension.valuativeRel K (L i)
  let : ∀ i, IsNonarchimedeanLocalField (L i) := fun i => FiniteExtension.isLocalField K (L i)
  let : ∀ i, IsModuleTopology K (L i) := fun i => isModuleTopologyOfFiniteDimensional
  let f := glCentralizerMatrixProductEquiv T g
  have hact : ∀ (b : glCentralizer T) v i, e (b.val.val *ᵥ v) i = (f b i).val *ᵥ e v i :=
    action_on_units T e g hg
  have hlat (v) : (∀ j, v j ∈ (valuation K).integer) ↔
      ∀ i j, e v i j ∈ (valuation (L i)).integer := by
    refine (hl v).trans (forall_congr' fun i => forall_congr' fun j => ?_)
    exact extension_integer (K := K) (L i) _
  refine ⟨ι, inferInstance, L, inferInstance, inferInstance, inferInstance, fun i => inferInstance,
    inferInstance, inferInstance, fun i => extension_valuation (K := K) (L i), d, hd, x, e, f,
    hx, hxm, he, hlat, hact, ?_⟩
  intro b
  have hentry (a : glCentralizer T) := entries_iff_blocks (valuation K).integer
    (fun i => (valuation (L i)).integer) e hlat a.val (f a) (hact a)
  have hi := hentry b⁻¹
  rw [map_inv] at hi
  exact ((hentry b).and hi).trans forall_and.symm

end Langlands.BaseChange
