import Langlands.BaseChange.ScalarCoordinateLevi
import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerHilbertWeight

/-! # The centralizer character in product coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val IsUniformizingElement)
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel KTheory _root_.Matrix

attribute [local instance] trivialCoefficientAction

private theorem integral_diagonal {E : Type*} [Field E] [ValuativeRel E] {m : ℕ}
    (y : Fin m → Eˣ) (hy : ∀ i, valuation E (y i : E) = 1) :
    diagonalUnits y ∈ integralSubgroup (Fin m) (valuation E).integer := by
  rw [mem_integralSubgroup, ← map_inv]
  simp only [diagonalUnits_val, Matrix.diagonal_apply]
  constructor <;> intro i j <;> split
  · exact (hy i).le
  · exact zero_mem _
  · rw [Valuation.mem_integer_iff, Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀, hy, inv_one]
  · exact zero_mem _

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ} [NeZero n]
    {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, Algebra.IsSeparable F (L i)]
    [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)]
    [∀ i, (valuation F).HasExtension (valuation (L i))] {d : ι → ℕ}

/-- The product character on the general linear factors of the centralizer. -/
def kpIntegralHilbertProduct (hζ : (primitiveRoots n F).Nonempty)
    (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty) (k : ℤ) (x : ∀ i, (L i)ˣ) :
    (∀ i, GeneralLinear (d i) (L i)) →* rootsOfUnity n F := by
  let χ (i : ι) := (kpIntegralHilbertWeight hζ (hζL i) k (x i)).comp
    (determinant (n := d i))
  exact {
    toFun := fun z => ∏ i, χ i (z i)
    map_one' := by simp
    map_mul' := by intros; simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }

/-- With integral scalar coordinates and uniformizers inherited from the base, the
commutator is the product of the Hilbert weights on the relative determinants. -/
theorem kpIntegralCentralizerProductWeight
    (hζ : (primitiveRoots n F).Nonempty) (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (c k : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) =
      torusPairing (hilbertNormResiduePairing hζ ^ k) c t u)
    (hnF : (n : F) ≠ 0) (hnL : ∀ i, valuation (L i) (n : L i) = 1)
    (D : LocalSplitData (projection σ)) (s : GeneralLinear r F) (hs : s ∈ D.base)
    (hd : ∀ i, 0 < d i) (x : ∀ i, (L i)ˣ) (hx : ∀ i, valuation (L i) (x i : L i) = 1)
    (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (he : ∀ v i, e ((s ^ n).val *ᵥ v) i = (x i : L i) • e v i)
    (φ : (∀ i, GeneralLinear (d i) (L i)) →*
      Subgroup.centralizer ({s ^ n} : Set (GeneralLinear r F)))
    (hφ : ∀ y v i, e ((φ y).val.val *ᵥ v) i = (y i).val *ᵥ e v i)
    (hint : ∀ y, (∀ i, y i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer) →
      (φ y).val ∈ D.base)
    (hπ : ∀ i, ∃ π : Fˣ, IsUniformizingElement (valuation (L i))
      (Units.map (algebraMap F (L i)).toMonoidHom π))
    (y : ∀ i, GeneralLinear (d i) (L i)) :
    σ.centralizerCommutatorCharacter (s ^ n) (φ y) =
      kpIntegralHilbertProduct (d := d) hζ hζL k x y := by
  classical
  let G := fun i => GeneralLinear (d i) (L i)
  let χ (i : ι) := (kpIntegralHilbertWeight hζ (hζL i) k (x i)).comp
    (determinant (n := d i))
  let ψ := kpIntegralHilbertProduct (d := d) hζ hζL k x
  suffices (σ.centralizerCommutatorCharacter (s ^ n)).comp φ = ψ from DFunLike.congr_fun this y
  obtain ⟨B, z, a, hz, hblock⟩ := BaseChange.scalarCoordinateLevi (d := d) _ x e he
  apply MonoidHom.pi_ext
  intro i g
  let ρ := φ.comp (MonoidHom.mulSingle G i)
  let l : Fin (d i) := ⟨0, hd i⟩
  obtain ⟨j, hdet, ht⟩ := hblock i l
  obtain ⟨π, hπi⟩ := hπ i
  have hunit (u : (L i)ˣ) (hu : valuation (L i) (u : L i) = 1) :
      (ρ (diagonalUnits (Pi.mulSingle l u))).val ∈ D.base := by
    apply hint
    intro b
    change (Pi.mulSingle i (diagonalUnits (Pi.mulSingle l u)) : ∀ i, G i) b ∈ _
    by_cases h : b = i
    · subst b
      rw [Pi.mulSingle_eq_same]
      apply integral_diagonal
      intro p
      by_cases hp : p = l
      · subst p; rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hp, Units.val_one, map_one]
    · rw [Pi.mulSingle_eq_of_ne h]
      exact Subgroup.one_mem _
  let w := Units.map (algebraMap F (L i)).toMonoidHom π
  let U := (ρ (diagonalUnits (Pi.mulSingle l w))).val
  have hU (v b) : e (U.val *ᵥ v) b =
      ((Pi.mulSingle i (diagonalUnits (Pi.mulSingle l w)) : ∀ i, G i) b).val *ᵥ e v b :=
    hφ _ v b
  have htest : a * U * a⁻¹ = B.blockScalar F (Pi.mulSingle j π) := by
    apply ht
    · intro v
      rw [hU, Pi.mulSingle_eq_same, diagonalUnits_val, Matrix.mulVec_diagonal,
        Pi.mulSingle_eq_same, Algebra.smul_def]
      rfl
    · intro v b p h
      rw [hU]
      by_cases hb : b = i
      · subst b
        have hp : p ≠ l := fun heq => h (by rw [heq])
        rw [Pi.mulSingle_eq_same, diagonalUnits_val, Matrix.mulVec_diagonal,
          Pi.mulSingle_eq_of_ne hp, Units.val_one, one_mul]
      · rw [Pi.mulSingle_eq_of_ne hb, Units.val_one, Matrix.one_mulVec]
  have heq := kpIntegralCentralizerWeight_hilbert_of_blockScalar_uniformizer hζ (hζL i)
    σ c k hσ hnF (hnL i) D s hs ρ l π hπi hunit (x i) (hx i) B z j a hz hdet htest
  change σ.centralizerCommutatorCharacter (s ^ n) (ρ g) =
    ∏ b, χ b ((Pi.mulSingle i g : ∀ i, G i) b)
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
    exact DFunLike.congr_fun heq g
  · intro b _ hb
    rw [Pi.mulSingle_eq_of_ne hb, map_one]
  · simp

end Langlands.KazhdanPatterson
