import Langlands.Covering.KazhdanPatterson.KernelCoefficients
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Kazhdan–Patterson cocycles with the arithmetic coefficient group -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GeneralLinear.Iwasawa (diagonalUnits)
open KTheory (MilnorK2)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {r n : ℕ} {F : Type u} [Field F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

include hζ in
private theorem degree_ne_zero : (n : F) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).neZero'.out

omit [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H a b = 1)

omit [NeZero n] in
private theorem sym_inv_skew (h : ∀ a b, H a b * H b a = 1) (a b : Fˣ) :
    H⁻¹ a b * H⁻¹ b a = 1 := by
  change (H a b)⁻¹ * (H b a)⁻¹ = 1
  rw [mul_comm, ← mul_inv_rev, h, inv_one]

section CoverDegree

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

include hζ in
/-- Every fiber of the cover projection has as many points as the coefficient group. -/
theorem card_kp_projection_fiber (g : GeneralLinear r F) :
    Nat.card {x : σ.Extension // projection σ x = g} = n := by
  let e : rootsOfUnity n F ≃ {x : σ.Extension // projection σ x = g} :=
    { toFun := fun a => ⟨⟨a, g⟩, rfl⟩
      invFun := fun x => x.val.left
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (NormalizedTwoCocycle.Extension.ext rfl x.property.symm) }
  rw [← Nat.card_congr e]
  obtain ⟨ζ, hζ⟩ := hζ
  exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity

end CoverDegree

section HigherRank

variable (hc : (typeASteinbergProjection (r + 2) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r + 2) F))
  (k : MilnorK2 F ≃* (typeASteinbergProjection (r + 2) F).ker)

/-- The normalized Kazhdan–Patterson cocycle in ranks at least two, formed by the
inverse Hilbert pushout of the Milnor kernel and the determinant twist. -/
noncomputable def milnorKPCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear (r + 2) F) (rootsOfUnity n F) :=
  steinbergKPCocycle hc (milnorKernelCoefficient H hH k) n (degree_ne_zero hζ) coefficient_pow H c

include hζ hc in
/-- The coefficient law follows at every root from the Milnor symbol at one distinguished root. -/
theorem milnorKernelCoefficient_defect_of_one (β : TypeARoot ((r + 2) + 1))
    (hk : ∀ (a b : Fˣ), k (MilnorK2.symbol F a b) = typeASteinbergDefect β a b)
    (α : TypeARoot ((r + 2) + 1)) (a b : Fˣ) :
    milnorKernelCoefficient H hH k (typeASteinbergDefect α a b) = H⁻¹ a b := by
  apply steinbergDefectCoefficient_of_one hc _ n (degree_ne_zero hζ) coefficient_pow H⁻¹ β ?_ α a b
  intro a b
  rw [← hk, milnorKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, MilnorK2.lift_symbol]
  rfl

/-- The exact torus formula for the constructed higher-rank Bruhat cocycle. -/
theorem milnorKPCocycle_diagonal (β : TypeARoot ((r + 2) + 1))
    (hk : ∀ (a b : Fˣ), k (MilnorK2.symbol F a b) = typeASteinbergDefect β a b)
    (hskew : ∀ a b, H a b * H b a = 1) (c : ℤ) (t u : Fin (r + 2) → Fˣ) :
    milnorKPCocycle hζ H hH hc k c (diagonalUnits t, diagonalUnits u) = torusPairing H c t u :=
  steinbergKPCocycle_diagonal hc (milnorKernelCoefficient H hH k) n (degree_ne_zero hζ)
    coefficient_pow H c
    (fun i => milnorKernelCoefficient_defect_of_one hζ H hH hc k β hk (TypeARoot.simple i))
    (sym_inv_skew H hskew) t u

end HigherRank

section RankOne

variable (hc : (typeASteinbergProjection 1 F).ker ≤ Subgroup.center (TypeASteinbergGroup 1 F))
  (k : SymplecticSteinbergK2 F ≃* (typeASteinbergProjection 1 F).ker)

/-- The normalized cocycle in rank one uses the symplectic Steinberg kernel of `SL₂`. -/
noncomputable def symplecticKPCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F) :=
  steinbergKPCocycle hc (symplecticKernelCoefficient H hH k) n (degree_ne_zero hζ) coefficient_pow H c

include hζ hc in
/-- The coefficient law at every rank-one root follows from the symplectic symbol at one root. -/
theorem symplecticKernelCoefficient_defect_of_one (β : TypeARoot 2)
    (hk : ∀ (a b : Fˣ), k (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect β a b)
    (α : TypeARoot 2) (a b : Fˣ) :
    symplecticKernelCoefficient H hH k (typeASteinbergDefect α a b) = H⁻¹ a b := by
  apply steinbergDefectCoefficient_of_one hc _ n (degree_ne_zero hζ) coefficient_pow H⁻¹ β ?_ α a b
  intro a b
  rw [← hk, symplecticKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, SymplecticSteinbergK2.lift_symbol]
  rfl

private theorem diagonalUnits_det_rankOne (g : GeneralLinear 1 F) :
    diagonalUnits (fun _ : Fin 1 => GeneralLinear.determinant g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  fin_cases j
  simp [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.GeneralLinearGroup.val_det_apply]

/-- In rank one the cocycle on the entire group is the `c`-th Hilbert symbol of the determinants. -/
theorem symplecticKPCocycle_apply (β : TypeARoot 2)
    (hk : ∀ (a b : Fˣ), k (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect β a b)
    (hskew : ∀ a b, H a b * H b a = 1) (c : ℤ) (g h : GeneralLinear 1 F) :
    symplecticKPCocycle hζ H hH hc k c (g, h) = H (GeneralLinear.determinant g) (GeneralLinear.determinant h) ^ c := by
  let t (_ : Fin 1) := GeneralLinear.determinant g
  let u (_ : Fin 1) := GeneralLinear.determinant h
  have hdiag := steinbergKPCocycle_diagonal hc (symplecticKernelCoefficient H hH k) n (degree_ne_zero hζ)
    coefficient_pow H c
    (fun i => symplecticKernelCoefficient_defect_of_one hζ H hH hc k β hk (TypeARoot.simple i))
    (sym_inv_skew H hskew) t u
  change symplecticKPCocycle hζ H hH hc k c (diagonalUnits t, diagonalUnits u) = _ at hdiag
  rw [diagonalUnits_det_rankOne, diagonalUnits_det_rankOne, torusPairing_apply] at hdiag
  have hfilter : (Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun ij => ij.1 < ij.2) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _
    rw [Subsingleton.elim i.1 i.2]
    exact lt_irrefl _
  simpa [hfilter, t, u] using hdiag

end RankOne

end Langlands.KazhdanPatterson
