import Langlands.BaseChange.IntegralTorsionCentralizer
import Langlands.LocalField.TorsionGeneratorUniformizer
import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerProductWeight

/-! # The commutator on the centralizer of an integral torsion power -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange ValuativeRel KTheory _root_.Matrix _root_.Polynomial

attribute [local instance] trivialCoefficientAction

universe u

/-- The integral centralizer of the power of a tame torsion element has product
coordinates in which the commutator is given by the relative determinant characters. -/
def KPIntegralTorsionCentralizerCharacter (F : Type u) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n r : ℕ) [NeZero n] : Prop :=
  ∀ (hζ : (primitiveRoots n F).Nonempty) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (c k : ℤ), (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) =
      torusPairing (hilbertNormResiduePairing hζ ^ k) c t u) →
    valuation F (n : F) = 1 → ∀ D : LocalSplitData (projection σ),
    D.base.toSubgroup = integralSubgroup (Fin r) (valuation F).integer →
    ∀ s ∈ D.base, ∀ m : ℕ, valuation F (m : F) = 1 → s ^ m = 1 →
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra F (L i)) (_ : ∀ i, FiniteDimensional F (L i))
      (_ : ∀ i, TopologicalSpace (L i)) (_ : ∀ i, ValuativeRel (L i))
      (_ : ∀ i, IsNonarchimedeanLocalField (L i))
      (_ : ∀ i, (valuation F).HasExtension (valuation (L i)))
      (d : ι → ℕ) (_ : ∀ i, 0 < d i) (x : ∀ i, (L i)ˣ)
      (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty)
      (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
      (f : glCentralizer (s ^ n) ≃ₜ* (∀ i, GeneralLinear (d i) (L i))),
      Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) ∧
      (∀ i, x i ^ m = 1) ∧
      (∀ v i, e ((s ^ n).val *ᵥ v) i = (x i : L i) • e v i) ∧
      (∀ v, (∀ j, valuation F (v j) ≤ 1) ↔ ∀ i j, valuation (L i) (e v i j) ≤ 1) ∧
      (∀ (b : glCentralizer (s ^ n)) v i, e (b.val.val *ᵥ v) i = (f b i).val *ᵥ e v i) ∧
      (∀ b : glCentralizer (s ^ n), b.val ∈ D.base ↔
        ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer) ∧
      ∀ (b : glCentralizer (s ^ n)) (hb : b.val ∈ Subgroup.centralizer {s ^ n}),
        σ.centralizerCommutatorCharacter (s ^ n) ⟨b.val, hb⟩ =
          kpIntegralHilbertProduct (d := d) hζ hζL k x (f b)

set_option maxHeartbeats 900000 in
theorem kpIntegralTorsionCentralizerCharacter {F : Type u} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n r : ℕ} [NeZero n] :
    KPIntegralTorsionCentralizerCharacter F n r := by
  classical
  intro hζ σ c k hσ hn D hD s hs m hm hsm
  have hsn : (s ^ n) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hsm, one_pow]
  have hsK : s ^ n ∈ integralSubgroup (Fin r) (valuation F).integer := by
    rw [← hD]
    exact D.base.toSubgroup.pow_mem hs n
  obtain ⟨ι, _, L, _, _, _, _, _, _, _, d, hd, t, e, f, ht, htm, he, hl, hf, hint⟩ :=
    integralTorsionCentralizer (K := F) (r := r) (s ^ n) m hm hsn hsK
  let : ∀ i, CharZero (L i) := fun i => charZero_of_injective_algebraMap (algebraMap F (L i)).injective
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have htmi (i : ι) : t i ^ m = 1 := congrFun htm i
  let x (i : ι) : (L i)ˣ := (IsUnit.of_pow_eq_one (htmi i) hm0).unit
  have hx (i : ι) : valuation (L i) (x i : L i) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hm0).mp
    change valuation (L i) (t i) ^ m = 1
    rw [← map_pow, htmi, map_one]
  have hζL (i : ι) : (primitiveRoots n (L i)).Nonempty := by
    obtain ⟨ζ, hζ'⟩ := hζ
    exact ⟨algebraMap F (L i) ζ, (mem_primitiveRoots (NeZero.pos n)).mpr
      (((mem_primitiveRoots (NeZero.pos n)).mp hζ').map_of_injective (algebraMap F (L i)).injective)⟩
  have hnL (i : ι) : valuation (L i) (n : L i) = 1 := by
    rw [← map_natCast (algebraMap F (L i)), le_antisymm_iff,
      Valuation.HasExtension.val_map_le_one_iff (valuation F) (valuation (L i)), hn]
    refine ⟨le_rfl, ?_⟩
    rw [← not_lt, Valuation.HasExtension.val_map_lt_one_iff (valuation F) (valuation (L i)), hn]
    exact lt_irrefl _
  have hπ (i : ι) : ∃ π : Fˣ, IsUniformizingElement (valuation (L i))
      (Units.map (algebraMap F (L i)).toMonoidHom π) := by
    apply LocalField.torsionGeneratorUniformizer (K := F) (L := L i) (t i) m hm (htmi i)
    apply top_unique
    intro z _
    obtain ⟨p, hp⟩ := ht (Pi.single i z)
    have heq := congrFun hp i
    rw [aeval_pi_apply₂, Pi.single_eq_same] at heq
    rw [← heq]
    exact aeval_mem_adjoin_singleton F (t i)
  rw [← hD] at hint
  refine ⟨ι, inferInstance, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, d, hd, x, hζL, e, f, ht,
    fun i => Units.ext (by rw [Units.val_pow_eq_pow_val]; exact htmi i), he, hl, hf, hint, ?_⟩
  let φ := (MulEquiv.subgroupCongr (glCentralizer_eq_centralizer (s ^ n))).toMonoidHom.comp
    f.symm.toMonoidHom
  have hφ (y v i) : e ((φ y).val.val *ᵥ v) i = (y i).val *ᵥ e v i := by
    have h := hf (f.symm y) v i
    rw [f.apply_symm_apply] at h
    exact h
  have hi (y) (hy : ∀ i, y i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer) :
      (φ y).val ∈ D.base := by
    apply (hint (f.symm y)).mpr
    rwa [f.apply_symm_apply]
  intro b hb
  have hn0 : (n : F) ≠ 0 := fun h => by rw [h, map_zero] at hn; exact zero_ne_one hn
  have h := kpIntegralCentralizerProductWeight hζ hζL σ c k hσ hn0 hnL D s hs hd x hx e he
    φ hφ hi hπ (f b)
  have heq : φ (f b) = ⟨b.val, hb⟩ := by
    apply Subtype.ext
    change (f.symm (f b)).val = b.val
    exact congrArg Subtype.val (f.symm_apply_apply b)
  rwa [heq] at h

end Langlands.KazhdanPatterson
