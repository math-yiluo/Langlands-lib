import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalParameter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagSpaces
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries
import Langlands.LocalFactor.ArchimedeanAttachment

/-! # Principal series of the complex classical groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

/-! ### The upper triangular Borel pairs -/

/-- The strictly increasing self-dual labels `2x - (N - 1)` of the coordinates. -/
def borelLabel (N : ℕ) (x : Fin N) : ℤ := 2 * (x.val : ℤ) - ((N : ℤ) - 1)

theorem borelLabel_rev (N : ℕ) (x : Fin N) : borelLabel N x.rev = -borelLabel N x := by
  have h1 : x.rev.val = N - (x.val + 1) := Fin.val_rev x
  have h2 := x.isLt
  unfold borelLabel
  omega

theorem borelLabel_injective (N : ℕ) : Function.Injective (borelLabel N) := by
  intro x y h
  unfold borelLabel at h
  exact Fin.ext (by omega)

theorem borelLabel_isSelfDual (N : ℕ) : IsSelfDual (borelLabel N) := borelLabel_rev N

/-- The upper triangular Borel pair of `bcComplex b n`. -/
def bcBorel (b : Family) (n : ℕ) : FlagPair (bcComplex b n) (borelLabel (size b n)) :=
  bcFlag b n ℂ (isPositive_ofStar_complexMatrix _) _ (borelLabel_isSelfDual _)

theorem bcBorel_scalar (b : Family) (n : ℕ) : (bcBorel b n).HasScalarSplit :=
  bc_scalar ℂ b n _ _ _

/-- The elements of the Levi subgroup of the Borel pair are diagonal. -/
theorem bcBorel_levi_offDiag (b : Family) (n : ℕ) {g : points b n ℂ}
    (hg : g ∈ (bcBorel b n).pair.leviSubgroup) {x y : Index b n} (hxy : x ≠ y) :
    ((g : GeneralLinear (size b n) ℂ) : Mat b n ℂ) x y = 0 :=
  ((bcBorel b n).mem_levi_iff_of_scalar (bcBorel_scalar b n) g).mp hg x y
    fun h => hxy (borelLabel_injective _ h)

/-- The upper triangular Borel pair of `specialComplex m`. -/
def evenBorel (m : ℕ) : FlagPair (specialComplex m) (borelLabel (size .sp (m + 1))) :=
  specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) _ fun i => borelLabel_rev _ i

theorem not_isResidualPlane_borelLabel (N : ℕ) : ¬ IsResidualPlane (borelLabel N) := by
  rintro ⟨i, j, hij, hi, hj, -⟩
  exact hij (borelLabel_injective N (hi.trans hj.symm))

theorem evenBorel_scalar (m : ℕ) : (evenBorel m).HasScalarSplit :=
  special_scalar m true ℂ _ (fun h => by cases h) _ _
    fun _ => not_isResidualPlane_borelLabel _

theorem evenBorel_levi_offDiag (m : ℕ) {g : evenSO m true ℂ}
    (hg : g ∈ (evenBorel m).pair.leviSubgroup) {x y : Index .sp (m + 1)} (hxy : x ≠ y) :
    ((g : GeneralLinear (size .sp (m + 1)) ℂ) : Mat .sp (m + 1) ℂ) x y = 0 :=
  ((evenBorel m).mem_levi_iff_of_scalar (evenBorel_scalar m) g).mp hg x y
    fun h => hxy (borelLabel_injective _ h)

/-! ### Diagonal entries on a diagonal subgroup -/

section DiagonalUnits

variable {N : ℕ}

theorem diag_mul_apply {A B : Matrix (Fin N) (Fin N) ℂ} (hA : ∀ x y, x ≠ y → A x y = 0)
    (x : Fin N) : (A * B) x x = A x x * B x x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · intro y _ hy
    rw [hA x y (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

variable {H : Subgroup (GeneralLinear N ℂ)} (L : Subgroup H)
  (hL : ∀ g ∈ L, ∀ x y : Fin N, x ≠ y →
    (((g : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x y = 0)

include hL in
theorem diag_entry_mul_inv (g : L) (x : Fin N) :
    ((((g : H) : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x x *
      ((((g⁻¹ : L) : H) : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x x = 1 := by
  rw [← diag_mul_apply (hL g g.2) x, ← Units.val_mul]
  have h : ((g : H) : GeneralLinear N ℂ) * (((g⁻¹ : L) : H) : GeneralLinear N ℂ) = 1 := by
    rw [Subgroup.coe_inv, Subgroup.coe_inv, mul_inv_cancel]
  rw [h, Units.val_one, Matrix.one_apply_eq]

include hL in
theorem diag_entry_inv_mul (g : L) (x : Fin N) :
    ((((g⁻¹ : L) : H) : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x x *
      ((((g : H) : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x x = 1 := by
  rw [← diag_mul_apply (hL ((g⁻¹ : L) : H) (g⁻¹ : L).2) x, ← Units.val_mul]
  have h : (((g⁻¹ : L) : H) : GeneralLinear N ℂ) * ((g : H) : GeneralLinear N ℂ) = 1 := by
    rw [Subgroup.coe_inv, Subgroup.coe_inv, inv_mul_cancel]
  rw [h, Units.val_one, Matrix.one_apply_eq]

/-- The diagonal entries of the elements of a diagonal subgroup, as units. -/
def diagonalUnits : L →* (Fin N → ℂˣ) where
  toFun g x := ⟨_, _, diag_entry_mul_inv L hL g x, diag_entry_inv_mul L hL g x⟩
  map_one' := by
    funext x
    exact Units.ext (Matrix.one_apply_eq x)
  map_mul' g h := by
    funext x
    apply Units.ext
    change ((((g * h : L) : H) : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x x =
      ((((g : H) : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x x *
        ((((h : H) : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul]
    exact diag_mul_apply (hL g g.2) x

theorem diagonalUnits_apply (g : L) (x : Fin N) :
    ((diagonalUnits L hL g x : ℂˣ) : ℂ) =
      ((((g : H) : GeneralLinear N ℂ)) : Matrix (Fin N) (Fin N) ℂ) x x := rfl

theorem continuous_diagonalUnits : Continuous (diagonalUnits L hL) := by
  have hc : Continuous fun g : L => ((g : H) : GeneralLinear N ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hm : Continuous fun g : L =>
      (((g : H) : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
    Units.continuous_val.comp hc
  have hi : Continuous fun g : L =>
      (((((g : H) : GeneralLinear N ℂ))⁻¹ : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
    Units.continuous_coe_inv.comp hc
  refine continuous_pi fun x => Units.continuous_iff.mpr ⟨hm.matrix_elem x x, ?_⟩
  change Continuous fun g : L =>
    ((((g⁻¹ : L) : H) : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x x
  simp only [Subgroup.coe_inv]
  exact hi.matrix_elem x x

end DiagonalUnits

/-! ### The inducing data -/

section Inducing

variable {n N : ℕ}

/-- The character `t ↦ ∏ᵢ χᵢ(t_{r(i)})` of the diagonal torus. -/
def torusProduct (χ : TorusCharacter n) (r : Fin n → Fin N) : (Fin N → ℂˣ) →* ℂˣ where
  toFun t := ∏ i, χ i (t (r i))
  map_one' := by
    simp only [Pi.one_apply, map_one, Finset.prod_const_one]
  map_mul' t s := by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem continuous_torusProduct (χ : TorusCharacter n) (r : Fin n → Fin N) :
    Continuous (torusProduct χ r) := by
  show Continuous fun t : Fin N → ℂˣ => ∏ i, χ i (t (r i))
  exact continuous_finsetProd _ fun i _ => (map_continuous (χ i)).comp (continuous_apply (r i))

/-- The real linear form `H ↦ ∑ᵢ cᵢ H_{r(i), r(i)}` on the split part of a parabolic pair. -/
def exponentDual {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
    {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} (P : ParabolicPair R)
    (r : Fin n → Fin N) (c : Fin n → ℂ) : P.ComplexDual :=
  show P.splitPart →ₗ[ℝ] ℂ from
  { toFun := fun H => ∑ i, c i * (H : Matrix (Fin N) (Fin N) ℂ) (r i) (r i)
    map_add' := fun H H' => by
      simp only [Submodule.coe_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun a H => by
      simp only [Submodule.coe_smul, Matrix.smul_apply, Complex.real_smul, RingHom.id_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring }

theorem exponentDual_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
    {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} (P : ParabolicPair R)
    (r : Fin n → Fin N) (c : Fin n → ℂ) (H : P.splitPart) :
    (show P.splitPart →ₗ[ℝ] ℂ from exponentDual P r c) H =
      ∑ i, c i * (H : Matrix (Fin N) (Fin N) ℂ) (r i) (r i) := rfl

/-- The torus characters attached to a family of complex character data. -/
def dataCharacter (d : Fin n → ComplexCharacterData) : TorusCharacter n :=
  fun i => (d i).character

end Inducing

/-! ### The principal series of `Sp_{2n}(ℂ)` and `SO_{2n+1}(ℂ)` -/

section BC

variable (b : Family) {n : ℕ}

theorem bcBorel_zeroLevi_offDiag (n : ℕ) :
    ∀ g ∈ (bcBorel b n).pair.zeroLeviSubgroup, ∀ x y : Fin (size b n), x ≠ y →
      ((g : GeneralLinear (size b n) ℂ) : Matrix (Fin (size b n)) (Fin (size b n)) ℂ) x y = 0 :=
  fun _ hg _ _ hxy => bcBorel_levi_offDiag b n hg.1 hxy

/-- The character `δ_χ` of the compact part `⁰M` of the diagonal Levi subgroup of the Borel
pair: `g ↦ ∏ᵢ χᵢ(g_{i,i})`. -/
def bcInducing (χ : TorusCharacter n) : (bcBorel b n).pair.zeroLeviSubgroup →* ℂˣ :=
  (torusProduct χ (row b)).comp
    (diagonalUnits (bcBorel b n).pair.zeroLeviSubgroup (bcBorel_zeroLevi_offDiag b n))

theorem bcInducing_apply (χ : TorusCharacter n) (g : (bcBorel b n).pair.zeroLeviSubgroup) :
    bcInducing b χ g = ∏ i, χ i (diagonalUnits _ (bcBorel_zeroLevi_offDiag b n) g (row b i)) :=
  rfl

theorem continuous_bcInducing (χ : TorusCharacter n) : Continuous (bcInducing b χ) :=
  (continuous_torusProduct χ (row b)).comp (continuous_diagonalUnits _ _)

/-- The exponent `ν_χ ∈ 𝔞*_ℂ`, `H ↦ ∑ᵢ 2 sᵢ H_{i,i}`, of the character data
`χᵢ(z) = (z/‖z‖)^{kᵢ} ‖z‖^{2 sᵢ}`. -/
def bcExponent (d : Fin n → ComplexCharacterData) : (bcBorel b n).pair.ComplexDual :=
  exponentDual (bcBorel b n).pair (row b) fun i => 2 * (d i).exponent

/-- **The normalized principal series** `I(χ) = Ind_{MAN}^G(δ_χ ⊗ e^{ν_χ} ⊗ 1)` of
`Sp_{2n}(ℂ)` or `SO_{2n+1}(ℂ)` attached to character data `χ₁, …, χₙ` of `ℂˣ`. -/
def bcPrincipalSeries (d : Fin n → ComplexCharacterData) :
    HilbertRepresentation (points b n ℂ) :=
  (bcBorel b n).pair.normalizedInduction
    (HilbertRepresentation.ofCharacter (bcInducing b (dataCharacter d))
      (continuous_bcInducing b _))
    (bcExponent b d)

end BC

/-! ### The principal series of `SO_{2m+2}(ℂ)` -/

section Even

variable (m : ℕ)

theorem evenBorel_zeroLevi_offDiag :
    ∀ g ∈ (evenBorel m).pair.zeroLeviSubgroup, ∀ x y : Fin (size .sp (m + 1)), x ≠ y →
      ((g : GeneralLinear (size .sp (m + 1)) ℂ) :
        Matrix (Fin (size .sp (m + 1))) (Fin (size .sp (m + 1))) ℂ) x y = 0 :=
  fun _ hg _ _ hxy => evenBorel_levi_offDiag m hg.1 hxy

/-- The character `δ_χ` of the compact part `⁰M` of the diagonal Levi subgroup of the Borel
pair of `SO_{2m+2}(ℂ)`. -/
def evenInducing (χ : TorusCharacter (m + 1)) : (evenBorel m).pair.zeroLeviSubgroup →* ℂˣ :=
  (torusProduct χ (row .sp)).comp
    (diagonalUnits (evenBorel m).pair.zeroLeviSubgroup (evenBorel_zeroLevi_offDiag m))

theorem evenInducing_apply (χ : TorusCharacter (m + 1))
    (g : (evenBorel m).pair.zeroLeviSubgroup) :
    evenInducing m χ g =
      ∏ i, χ i (diagonalUnits _ (evenBorel_zeroLevi_offDiag m) g (row .sp i)) :=
  rfl

theorem continuous_evenInducing (χ : TorusCharacter (m + 1)) :
    Continuous (evenInducing m χ) :=
  (continuous_torusProduct χ (row .sp)).comp (continuous_diagonalUnits _ _)

/-- The exponent `ν_χ`, `H ↦ ∑ᵢ 2 sᵢ H_{i,i}`, for `SO_{2m+2}(ℂ)`. -/
def evenExponent (d : Fin (m + 1) → ComplexCharacterData) : (evenBorel m).pair.ComplexDual :=
  exponentDual (evenBorel m).pair (row .sp) fun i => 2 * (d i).exponent

/-- **The normalized principal series** `I(χ)` of `SO_{2m+2}(ℂ)` attached to character data
`χ₁, …, χ_{m+1}` of `ℂˣ`. -/
def evenPrincipalSeries (d : Fin (m + 1) → ComplexCharacterData) :
    HilbertRepresentation (evenSO m true ℂ) :=
  (evenBorel m).pair.normalizedInduction
    (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d))
      (continuous_evenInducing m _))
    (evenExponent m d)

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
