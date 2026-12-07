import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientShift

/-!
# Landing of numerators on flat sections

For a meromorphic presentation `P` between inductions `I(π̃, ·)`, `I(π̃', ·)` of character blocks of
the singleton shape, the numerator at `t` applied to the flat section through a fixed `K`-finite
vector `f₀` and moved back to the parameter `0` is a family of vectors of `I(π̃', 0)_K` whose image
under every linear functional is entire in `t`. This module also records that the cones of
permutations are nonempty open sets. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Cones of permutations -/

section Cone

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : ℝ)

/-- The cone `Re(s_i - s_j) > c` on the inversions of `σ` is open. -/
theorem isOpen_inversionCone :
    IsOpen {s : Fin n → ℂ | ∀ ij ∈ permutationInversions n σ, c < (s ij.1 - s ij.2).re} := by
  have e : {s : Fin n → ℂ | ∀ ij ∈ permutationInversions n σ, c < (s ij.1 - s ij.2).re} =
      ⋂ ij ∈ permutationInversions n σ, {s : Fin n → ℂ | c < (s ij.1 - s ij.2).re} := by
    ext s
    simp
  rw [e]
  exact isOpen_biInter_finset fun ij _ => isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply _).sub (continuous_apply _)))

/-- The cone `Re(s_i - s_j) > c` on the inversions of `σ` is nonempty. -/
theorem inversionCone_nonempty :
    {s : Fin n → ℂ | ∀ ij ∈ permutationInversions n σ, c < (s ij.1 - s ij.2).re}.Nonempty := by
  refine ⟨fun i => (((|c| + 1) * ((σ i : ℕ) : ℝ) : ℝ) : ℂ), fun ij hij => ?_⟩
  rw [mem_permutationInversions_iff] at hij
  simp only [Complex.sub_re, Complex.ofReal_re]
  have h1 : ((σ ij.2 : ℕ) : ℝ) + 1 ≤ ((σ ij.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hij.2
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |c| + 1), le_abs_self c]

end Cone

/-- The value at `k ∈ K` of a `K`-finite function of `I(π, s)` is its compact picture at `(k, 1)`. -/
theorem apply_eq_compactRestriction_one {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) :
    (f : Langlands.GeneralLinear N F → ℂ) k = compactRestriction f k 1 := by
  change f.val k.val = (inducingCharacter B s (1 : B.Levi F))⁻¹ * f.val (B.leviEmbedding F 1 * k.val)
  rw [PrincipalSeries.inducingCharacter_one, inv_one, map_one, one_mul, one_mul]

/-! ### Landing -/

section Landing

variable {πt πt' : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length,
    Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
  (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
  (χt' : ∀ p : Fin (singletons N).length,
    Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (hχt' : ∀ p (v : (πt' p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1)
  (hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈ (πt' p).space)
  {θ' : (Fin (singletons N).length → ℂ) → Fin (singletons N).length → ℂ}
  (P : MeromorphicFamily πt πt' id θ')

/-- The numerator of `P` at `t` on the flat section through `I(π̃, u₀)`, moved to `I(π̃', 0)`:
`f₀ ↦ h̃_{-θ'(t)} · num(t)(h̃_{t - u₀} f₀)`. -/
def landing (u₀ t : Fin (singletons N).length → ℂ) :
    inducedKFinite πt u₀ →ₗ[ℂ] inducedKFinite πt' 0 :=
  (borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem (θ' t) 0 ∘ₗ
    (P.num t).1 ∘ₗ
    (borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t

/-- The numerator on a flat section is the flat section through its landing. -/
theorem num_shift_coe (u₀ t : Fin (singletons N).length → ℂ) (f₀ : inducedKFinite πt u₀) :
    (((P.num t).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t f₀) :
          inducedKFinite πt' (θ' t)) : Langlands.GeneralLinear N F → ℂ) =
      (borelFlatWeight (F := F) (N := N)).flat (θ' t)
        (landing χt hχt hχtmem χt' hχt' hχt'mem P u₀ t f₀) := by
  set G := ((P.num t).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t f₀))
  have hG : G = (borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem 0 (θ' t)
      ((borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem (θ' t) 0 G) := by
    rw [FlatWeight.shift_shift, FlatWeight.shift_self]
  rw [hG, FlatWeight.shift_apply_coe, sub_zero]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The coefficients of the landing are entire: for every linear functional `Λ` on
`I(π̃', 0)_K`, `t ↦ Λ(landing u₀ t f₀)` is entire. -/
theorem differentiable_landing (u₀ : Fin (singletons N).length → ℂ)
    (Λ : inducedKFinite πt' 0 →ₗ[ℂ] ℂ) (f₀ : inducedKFinite πt u₀) :
    Differentiable ℂ fun t => Λ (landing χt hχt hχtmem χt' hχt' hχt'mem P u₀ t f₀) := by
  classical
  let Φ : (Fin (singletons N).length → ℂ) → inducedKFinite πt u₀ →ₗ[ℂ]
      (unitaryCompact F N → ℂ) := fun t =>
    kRestriction _ ∘ₗ landing χt hχt hχtmem χt' hχt' hχt'mem P u₀ t
  have hK : ∀ t k (f : inducedKFinite πt t),
      (P.num t).1 (inducedRep πt t k f) =
      inducedRep πt' (θ' t) k ((P.num t).1 f) :=
    fun t => (HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).2).1
  have hΦ : ∀ t v k, Φ t v k = P.chartNumerator t (compactRestriction v) k 1 := by
    intro t v k
    change kRestriction _ ((borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem (θ' t) 0
      ((P.num t).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t v))) k = _
    rw [FlatWeight.kRestriction_shift, kRestriction_apply, apply_eq_compactRestriction_one,
      P.chart]
    exact congrArg (fun φ => P.chartNumerator t φ k 1)
      ((borelFlatWeight (F := F) (N := N)).compactRestriction_shift χt hχt hχtmem u₀ t v)
  have hΦd : ∀ v k, Differentiable ℂ fun t => Φ t v k := by
    intro v k
    simp only [hΦ]
    exact P.chartNumerator_differentiable (compactRestriction v) k 1
  have hequiv : ∀ t v k, Φ t v k = Φ t (inducedRep πt u₀ (compactToUnitary k) v) 1 := by
    intro t v k
    change kRestriction _ ((borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem (θ' t) 0
      ((P.num t).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t v))) k =
      kRestriction _ ((borelFlatWeight (F := F) (N := N)).shift χt' hχt' hχt'mem (θ' t) 0
      ((P.num t).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem u₀ t
          (inducedRep πt u₀ (compactToUnitary k) v)))) 1
    rw [FlatWeight.kRestriction_shift, FlatWeight.kRestriction_shift, FlatWeight.shift_inducedRep,
      hK, kRestriction_inducedRep, compactRight_apply_one]
  have hfin : ∀ v : inducedKFinite πt u₀, ∃ E : Submodule ℂ (inducedKFinite πt u₀),
      FiniteDimensional ℂ E ∧ ∀ k, inducedRep πt u₀ (compactToUnitary k) v ∈ E := by
    intro v
    let S := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (v : Langlands.GeneralLinear N F → ℂ))
    have hv : (v : Langlands.GeneralLinear N F → ℂ) ∈ inducedSpace πt u₀ ⊓
        kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
          (unitaryCompact F N) := v.2
    have hS : FiniteDimensional ℂ S := (Submodule.mem_inf.mp hv).2
    refine ⟨S.comap (inducedKFinite πt u₀).subtype, ?_, fun k => ?_⟩
    · refine FiniteDimensional.of_injective
        ((inducedKFinite πt u₀).subtype.restrict (p := S.comap (inducedKFinite πt u₀).subtype)
          (q := S) fun x hx => hx) ?_
      intro x y hxy
      have h2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h2)
    · change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (Unitary.toUnits (compactToUnitary k)) (v : Langlands.GeneralLinear N F → ℂ) ∈ S
      rw [toUnits_compactToUnitary]
      exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨hmem, hdiff⟩ := exists_landing Φ hΦd
    (fun k v => inducedRep πt u₀ (compactToUnitary k) v) hequiv hfin
    (LinearMap.range (kRestriction (inducedKFinite πt' 0))) isOpen_univ Set.univ_nonempty
    fun s _ v => LinearMap.mem_range_self (kRestriction (inducedKFinite πt' 0))
      (landing χt hχt hχtmem χt' hχt' hχt'mem P u₀ s v)
  have hinj := kRestriction_injective χt' hχt' (0 : Fin (singletons N).length → ℂ)
  let e := LinearEquiv.ofInjective (kRestriction (inducedKFinite πt' 0)) hinj
  have he : ∀ t, e.symm ⟨Φ t f₀, hmem t f₀⟩ = landing χt hχt hχtmem χt' hχt' hχt'mem P u₀ t f₀ := by
    intro t
    apply hinj
    change kRestriction _ (e.symm ⟨Φ t f₀, hmem t f₀⟩) = Φ t f₀
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have := hdiff (Λ ∘ₗ e.symm.toLinearMap) f₀
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he] at this
  exact this

end Landing

end Langlands.NormalizedIntertwining.Archimedean
