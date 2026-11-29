import Langlands.BushnellKutzko.HeisenbergIntertwiningComparison
import Langlands.Representation.FiniteQuotientProjection

/-!
# A split occurrence of a scalar extension from an eigenvector
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.FiniteQuotientAveraging

universe uG uV uM

variable {G : Type uG} [Group G] {H J : Subgroup G} (hHJ : H ≤ J) (χ : H →* ℂˣ)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {M : Type uM} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

/-- **A split occurrence from an eigenvector.** Let `σ` be an irreducible finite-dimensional
representation of `J` acting through the scalars `χ` on `H ≤ J`, with trace zero off `H`, where
`J` normalizes `H`. Let `μ` be a finite-dimensional representation of `J`, and let `N` be a
normal finite-index subgroup of `J` inside `H`, acting trivially on both. If `μ` has a nonzero
vector on which `H` acts through `χ`, then `σ` is a direct summand of `μ`: there are
`J`-equivariant maps `i : σ → μ` and `p : μ → σ` with `p ∘ i = id`. -/
theorem exists_split_of_eigenvector (σ : Representation ℂ J V) [σ.IsIrreducible]
    (μ : Representation ℂ J M) (N : Subgroup J) [N.Normal] [N.FiniteIndex]
    (hNH : N ≤ H.subgroupOf J) (hNμ : N ≤ μ.ker) (hNσ : N ≤ σ.ker)
    (hσ : ∀ a : H, σ (Subgroup.inclusion hHJ a) = ((χ a : ℂˣ) : ℂ) • LinearMap.id)
    (htrace : ∀ g : J, (g : G) ∉ H → σ.character g = 0)
    (hnorm : ∀ (j : J) (a : H), (j : G) * a * (j : G)⁻¹ ∈ H)
    (v : M) (hv : v ≠ 0)
    (hev : ∀ a : H, μ (Subgroup.inclusion hHJ a) v = ((χ a : ℂˣ) : ℂ) • v) :
    ∃ (i : σ.IntertwiningMap μ) (p : μ.IntertwiningMap σ), ∀ w, p (i w) = w := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ J) σ.asModule
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let : Fintype (J ⧸ N) := Fintype.ofFinite _
  let : Invertible (Fintype.card (J ⧸ N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- `χ` is invariant under conjugation by `J`
  have hχ (j : J) (a : H) : χ ⟨_, hnorm j a⟩ = χ a := by
    have h1 : σ (Subgroup.inclusion hHJ ⟨_, hnorm j a⟩) =
        σ j * σ (Subgroup.inclusion hHJ a) * σ j⁻¹ := by
      rw [← map_mul, ← map_mul]
      rfl
    rw [hσ, hσ] at h1
    have h2 := LinearMap.congr_fun h1 v₀
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply, map_smul] at h2
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h2
    exact Units.ext (smul_left_injective ℂ hv₀ h2)
  -- the `χ`-eigenspace is a subrepresentation
  let E : Subrepresentation μ :=
    { toSubmodule :=
        { carrier := {m | ∀ a : H, μ (Subgroup.inclusion hHJ a) m = ((χ a : ℂˣ) : ℂ) • m}
          add_mem' := fun {m m'} hm hm' a => by rw [map_add, hm a, hm' a, smul_add]
          zero_mem' := fun a => by rw [map_zero, smul_zero]
          smul_mem' := fun c m hm a => by rw [map_smul, hm a, smul_comm] }
      apply_mem_toSubmodule := fun j m hm a => by
        set a' : H := ⟨(j : G)⁻¹ * a * j, by
          simpa only [Subgroup.coe_inv, inv_inv] using hnorm j⁻¹ a⟩
        have ha : Subgroup.inclusion hHJ a * j = j * Subgroup.inclusion hHJ a' := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inclusion, a']
          group
        have hχa : χ a' = χ a := by
          have := hχ j a'
          have he : (⟨(j : G) * a' * (j : G)⁻¹, hnorm j a'⟩ : H) = a := by
            apply Subtype.ext
            simp only [a']
            group
          rw [he] at this
          exact this.symm
        rw [← Module.End.mul_apply, ← map_mul, ha, map_mul, Module.End.mul_apply, hm a', map_smul,
          hχa] }
  let ρE := E.toRepresentation
  have hρE (a : H) : ρE (Subgroup.inclusion hHJ a) = ((χ a : ℂˣ) : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    exact m.2 a
  have hNρE : N ≤ ρE.ker := by
    intro n hn
    rw [MonoidHom.mem_ker]
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    change μ n m = m
    rw [show μ n = 1 from hNμ hn]
    rfl
  have hvE : v ∈ E := hev
  have hEpos : 0 < Module.finrank ℂ E.toSubmodule := by
    have : Nontrivial E.toSubmodule := ⟨⟨⟨v, hvE⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hfin := HeisenbergCharacter.finrank_intertwiningMap_mul_relIndex hHJ χ ρE σ N hNH hNρE hNσ
    hρE hσ htrace
  have hpos : 0 < Module.finrank ℂ (ρE.IntertwiningMap σ) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hfin
    exact (Nat.mul_ne_zero (Module.finrank_pos (R := ℂ) (M := V)).ne' hEpos.ne') hfin.symm
  have : Nontrivial (ρE.IntertwiningMap σ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨p₁, hp₁⟩ := exists_ne (0 : ρE.IntertwiningMap σ)
  have hsurj : Function.Surjective p₁ :=
    (IsIrreducible.surjective_or_eq_zero p₁).resolve_right hp₁
  obtain ⟨s₀, hs₀⟩ := p₁.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  -- average the section
  let s₀N : IntertwiningMap (σ.comp N.subtype) (ρE.comp N.subtype) :=
    ⟨s₀, fun n => by
      have h1 : σ (n : J) = 1 := hNσ n.2
      have h2 : ρE (n : J) = 1 := hNρE n.2
      change s₀ ∘ₗ σ (n : J) = ρE (n : J) ∘ₗ s₀
      rw [h1, h2]
      rfl⟩
  let s := intertwinerAverage σ ρE N s₀N
  have hps (w : V) : p₁ (s w) = w := by
    rw [intertwinerAverage_apply σ ρE N s₀N Quotient.out (fun q => Quotient.out_eq q), map_smul,
      map_sum]
    have hterm (q : J ⧸ N) : p₁ (ρE q.out (s₀ (σ q.out⁻¹ w))) = w := by
      rw [IntertwiningMap.isIntertwining ρE σ p₁]
      have := LinearMap.congr_fun hs₀ (σ q.out⁻¹ w)
      change p₁ (s₀ (σ q.out⁻¹ w)) = σ q.out⁻¹ w at this
      rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    change ⅟(Fintype.card (J ⧸ N) : ℂ) • ∑ q : J ⧸ N, p₁ (ρE q.out (s₀ (σ q.out⁻¹ w))) = w
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  -- the inclusion into `μ` and an averaged retraction
  let i : σ.IntertwiningMap μ :=
    ⟨E.toSubmodule.subtype ∘ₗ s.toLinearMap, fun j => by
      apply LinearMap.ext
      intro w
      change ((s (σ j w) : E.toSubmodule) : M) = μ j (s w : E.toSubmodule)
      rw [IntertwiningMap.isIntertwining _ _ s]
      rfl⟩
  have hinj : Function.Injective i := by
    intro w w' h
    have h' : s w = s w' := Subtype.ext h
    rw [← hps w, ← hps w', h']
  obtain ⟨r₀, hr₀⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let r₀N : IntertwiningMap (μ.comp N.subtype) (σ.comp N.subtype) :=
    ⟨r₀, fun n => by
      have h1 : σ (n : J) = 1 := hNσ n.2
      have h2 : μ (n : J) = 1 := hNμ n.2
      change r₀ ∘ₗ μ (n : J) = σ (n : J) ∘ₗ r₀
      rw [h1, h2]
      rfl⟩
  refine ⟨i, intertwinerAverage μ σ N r₀N, ?_⟩
  exact intertwinerAverage_leftInverse μ σ N r₀N i (fun w => LinearMap.congr_fun hr₀ w)

end Langlands.BushnellKutzko
