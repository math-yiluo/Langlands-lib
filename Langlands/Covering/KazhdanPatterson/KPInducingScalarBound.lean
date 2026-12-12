import Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound
import Langlands.Representation.Jacquet.IwahoriModulusIndex
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # A strict bound for scalar quotients of Jacquet modules -/

noncomputable section

namespace Langlands.Jacquet

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

/-- A nonzero eigenfunctional on ordinary coinvariants, tested on powers of a weak
contraction with disjoint cells. The twisting character need only be trivial on `K`. -/
theorem strict_bound_of_coinvariant_functional
    (haar : Measure (G ⧸ Subgroup.center G)) [haar.IsHaarMeasure]
    (π : SmoothRep ℂ G) (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    (hsq : (π.twist χ hχ).IsSquareIntegrableModuloCenter haar)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hker : K.toSubgroup ≤ χ.ker)
    (N M O : Subgroup G) (hN : IsClosed (N : Set G))
    (hMN : M ≤ Subgroup.normalizer (N : Set G)) (hMO : M ≤ Subgroup.normalizer (O : Set G))
    (hfactor : ∀ k ∈ K, ∃ l ∈ K.toSubgroup ⊓ O, ∃ m ∈ K.toSubgroup ⊓ M,
      ∃ u ∈ K.toSubgroup ⊓ N, k = l * m * u)
    (hunique : ∀ l ∈ O, ∀ m ∈ M, ∀ u ∈ N, ∀ l' ∈ O, ∀ m' ∈ M, ∀ u' ∈ N,
      l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u')
    (hZ : Subgroup.center G ≤ M) (g : M) (hg : g ∈ Subgroup.center M)
    (hw : IsWeakIwahoriContraction K N M O g.val)
    (hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => centralCell K (g.val ^ n)))
    (f : Module.Dual ℂ (Coinvariants π.representation N)) (μ : ℂ)
    (he : ∀ y, f (action π.representation N M hMN g y) = μ * f y)
    (v : fixedVectors π.representation K.toSubgroup) (hv : f (mk π.representation N v) ≠ 0) :
    (iwahoriIndex K N g.val : ℝ) * ‖(χ g.val : ℂ) * μ‖ ^ 2 < 1 := by
  obtain ⟨c, hL⟩ := hsq
  let ρ := π.representation
  let ρ' := (π.twist χ hχ).representation
  have hχK (k : G) (hk : k ∈ K) (y : π) : ρ' k y = ρ k y := by
    change (χ k : ℂ) • ρ k y = _
    rw [show χ k = 1 from hker hk, Units.val_one, one_smul]
  let x : fixedVectors ρ' K.toSubgroup := ⟨v.val, fun k => (hχK k k.property _).trans (v.property k)⟩
  let ℓ : Module.Dual ℂ π := (f.comp (mk ρ N)).comp (Compact.averageMap ρ π.isSmooth K hK)
  have hℓK (k : G) (hk : k ∈ K) (y : π) : ℓ (ρ' k y) = ℓ y := by
    simp only [ℓ, LinearMap.comp_apply, hχK k hk, averageMap_apply_of_mem ρ π.isSmooth K hK hk]
  have hℓ : ℓ ∈ smoothVectors ρ'.dual := by
    refine ⟨K, fun k => ?_⟩
    change ρ'.dual k ℓ = ℓ
    ext y
    rw [Representation.dual_apply, Module.Dual.transpose_apply]
    exact hℓK _ (K.inv_mem k.property) y
  have hpow (n : ℕ) (y : Coinvariants ρ N) :
      f (action ρ N M hMN (g ^ n) y) = μ ^ n * f y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, he, ih, pow_succ', mul_assoc]
  have hcoef (n : ℕ) : ℓ (ρ' (g.val ^ n) x) = ((χ g.val : ℂ) * μ) ^ n * f (mk ρ N v) := by
    change ℓ ((χ (g.val ^ n) : ℂ) • ρ (g.val ^ n) v) = _
    rw [map_smul, smul_eq_mul, map_pow, Units.val_pow_eq_pow_val, mul_pow, mul_assoc]
    congr 1
    have hc := mk_compressedAction_of_factor ρ π.isSmooth K hK N M O hMN hfactor (g ^ n)
      (fun l hl => ((hw.pow n).lower l hl).1) (fun m hm => ((hw.pow n).levi m hm).1) v
    exact (congrArg f hc).trans (hpow n _)
  have hbase : haar (QuotientGroup.mk '' (K : Set G)) ≠ 0 :=
    ((QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos haar
      ⟨_, Set.mem_image_of_mem _ K.one_mem⟩).ne'
  have hvol (n : ℕ) : (iwahoriIndex K N g.val : ℝ≥0∞) ^ n *
      haar (QuotientGroup.mk '' (K : Set G)) ≤ haar (centralCell K (g.val ^ n)) := by
    have hc (m : G) (hm : m ∈ M) : Commute m g.val :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨m, hm⟩)
    rw [measure_centralCell haar hfactor hunique hZ hMN hMO
      (fun m hm => ((hc m hm).pow_right n).eq) hK hN (hw.pow n)]
    have heq : iwahoriIndex K N (g.val ^ n) = iwahoriIndex K N g.val ^ n := by
      induction n with
      | zero =>
        simp [iwahoriIndex, conjRadicalPiece]
        exact fun y hy => ⟨y, hy, rfl⟩
      | succ n ih => rw [pow_succ', iwahoriIndex_mul hw (hw.pow n), ih, pow_succ]
    rw [heq, Nat.cast_pow]
  have h := weight_mul_enorm_sq_lt_one_of_memLp_cells haar ρ' c K _ _ _ hbase hdisj hvol
    x ℓ hℓK _ _ hv hcoef (hL ⟨ℓ, hℓ⟩ x)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact ENNReal.ofReal_lt_one.mp h

end Langlands.Jacquet
