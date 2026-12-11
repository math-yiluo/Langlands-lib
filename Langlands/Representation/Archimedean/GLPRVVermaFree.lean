import Langlands.Representation.Archimedean.LowerVermaPBW

/-!
# Lower Verma modules of `𝔤𝔩_n(ℂ)` are free over `U(𝔫⁺)`

For the lower Verma module `M⁻(λ) = U / (U𝔫⁻ + Σ_p U(E_pp - λ_p))` of the Library module
`LowerVerma`, the map `y ↦ y · gen` is injective on the image of `U(𝔫⁺)` in `U = U(𝔤𝔩_n(ℂ))`.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open Langlands.Archimedean.VermaPBW Langlands.Algebra.UniversalEnveloping Kostant

set_option autoImplicit false

variable (n : ℕ) (lam : Fin n → ℂ)

/-- The inclusion `U(𝔫⁺) → U(𝔤𝔩_n)`. -/
abbrev incUp : UniversalEnvelopingAlgebra ℂ (nUp n) →ₐ[ℂ] VermaGL.glU n :=
  subInc n _ (up_trans n)

/-- The inclusion `U(𝔟⁻) → U(𝔤𝔩_n)`. -/
abbrev incLo : UniversalEnvelopingAlgebra ℂ (bLo n) →ₐ[ℂ] VermaGL.glU n :=
  subInc n _ (lo_trans n)

/-- The character of `U(𝔟⁻)` attached to `λ`. -/
abbrev chiLo : UniversalEnvelopingAlgebra ℂ (bLo n) →ₐ[ℂ] ℂ :=
  subChar n _ (lo_trans n) (muLo n lam)

/-- The upper part of a multi-index. -/
abbrev upPart (α : Idx n →₀ ℕ) : UpIdx n →₀ ℕ := α.subtypeDomain fun c => c.1 < c.2

/-- The lower part of a multi-index. -/
abbrev loPart (α : Idx n →₀ ℕ) : LoIdx n →₀ ℕ := α.subtypeDomain fun c => ¬ c.1 < c.2

/-- The multi-index with given upper and lower parts. -/
def combine (β : UpIdx n →₀ ℕ) (γ : LoIdx n →₀ ℕ) : Idx n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun c => if h : c.1 < c.2 then β ⟨c, h⟩ else γ ⟨c, h⟩)

theorem upPart_combine (β : UpIdx n →₀ ℕ) (γ : LoIdx n →₀ ℕ) :
    upPart n (combine n β γ) = β := by
  ext c
  simp [combine, c.2]

theorem loPart_combine (β : UpIdx n →₀ ℕ) (γ : LoIdx n →₀ ℕ) :
    loPart n (combine n β γ) = γ := by
  ext c
  simp [combine, c.2]

theorem basisU_combine (β : UpIdx n →₀ ℕ) (γ : LoIdx n →₀ ℕ) :
    basisU n (combine n β γ) = incUp n (monoUp n β) * incLo n (monoLo n γ) := by
  have h1 := upPart_combine n β γ
  have h2 := loPart_combine n β γ
  simp only [upPart, loPart] at h1 h2
  rw [basisU_eq_subInc, h1, h2]

/-- The projection `π : U → U` with `π(E^{α⁺} E^{α⁻}) = χ_λ(E^{α⁻}) E^{α⁺}`. -/
def piProj : VermaGL.glU n →ₗ[ℂ] VermaGL.glU n :=
  (basisU n).constr ℂ fun α => chiLo n lam (monoLo n (loPart n α)) • incUp n (monoUp n (upPart n α))

theorem piProj_basisU (α : Idx n →₀ ℕ) :
    piProj n lam (basisU n α) =
      chiLo n lam (monoLo n (loPart n α)) • incUp n (monoUp n (upPart n α)) := by
  rw [piProj, Module.Basis.constr_basis]

theorem span_monoLo :
    ⊤ ≤ Submodule.span ℂ (Set.range (monoLo n)) :=
  top_le_span_subMonomial n _ (lo_trans n) (loList n) (loList_nodup n) (mem_loList n)

theorem span_monoUp :
    ⊤ ≤ Submodule.span ℂ (Set.range (monoUp n)) :=
  top_le_span_subMonomial n _ (up_trans n) (upList n) (upList_nodup n) (mem_upList n)

theorem piProj_up_mul_lo (β : UpIdx n →₀ ℕ) (z : UniversalEnvelopingAlgebra ℂ (bLo n)) :
    piProj n lam (incUp n (monoUp n β) * incLo n z) = chiLo n lam z • incUp n (monoUp n β) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (monoLo n)) := span_monoLo n trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    rw [← basisU_combine, piProj_basisU, upPart_combine, loPart_combine]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, add_smul]
  | smul c x _ hx => rw [map_smul, mul_smul_comm, map_smul, hx, map_smul, smul_eq_mul, mul_smul]

theorem piProj_mul_incLo (u : VermaGL.glU n) (y : UniversalEnvelopingAlgebra ℂ (bLo n)) :
    piProj n lam (u * incLo n y) = chiLo n lam y • piProj n lam u := by
  have key : ∀ α, piProj n lam (basisU n α * incLo n y) =
      chiLo n lam y • piProj n lam (basisU n α) := by
    intro α
    rw [piProj_basisU]
    conv_lhs => rw [basisU_eq_subInc, mul_assoc, ← map_mul, piProj_up_mul_lo, map_mul]
    rw [smul_smul, mul_comm]
  have hu : u ∈ Submodule.span ℂ (Set.range (basisU n)) := by
    rw [(basisU n).span_eq]; trivial
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    exact key α
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul, map_add, hx, hz, map_add, smul_add]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_comm]

/-- `π` kills the lower Verma ideal. -/
theorem piProj_eq_zero_of_mem (x : VermaGL.glU n) (hx : x ∈ VermaGL.lowerVermaIdeal n lam) :
    piProj n lam x = 0 := by
  let K : Submodule (VermaGL.glU n) (VermaGL.glU n) :=
    { carrier := {x | ∀ u, piProj n lam (u * x) = 0}
      add_mem' := by
        intro a b ha hb u
        rw [mul_add, map_add, ha u, hb u, add_zero]
      zero_mem' := by intro u; simp
      smul_mem' := by
        intro c a ha u
        rw [smul_eq_mul, ← mul_assoc]
        exact ha (u * c) }
  have hle : VermaGL.lowerVermaIdeal n lam ≤ K := by
    rw [VermaGL.lowerVermaIdeal, Submodule.span_le]
    rintro s (⟨p, q, hqp, rfl⟩ | ⟨p, rfl⟩) u
    · have hX : ∀ i j, ¬ ¬ i < j → (Matrix.single p q (1 : ℂ)) i j = 0 := by
        intro i j hij
        rw [Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact absurd (not_not.mp hij) (lt_asymm hqp)
        · rfl
      let X : bLo n := ⟨Matrix.single p q 1, fun i j h => by
        rw [Matrix.single_apply]
        split_ifs with h'
        · obtain ⟨rfl, rfl⟩ := h'
          exact absurd (not_not.mp h) (lt_asymm hqp)
        · rfl⟩
      have hs : VermaGL.unitU n p q = incLo n (UniversalEnvelopingAlgebra.ι ℂ X) := by
        rw [subInc_ι]
      change piProj n lam (u * VermaGL.unitU n p q) = 0
      rw [hs, piProj_mul_incLo, subChar_ι, muLo_apply]
      have : ∀ r, (X : Matrix (Fin n) (Fin n) ℂ) r r = 0 := by
        intro r
        change (Matrix.single p q (1 : ℂ)) r r = 0
        rw [Matrix.single_apply]
        split_ifs with h'
        · obtain ⟨rfl, h2⟩ := h'
          exact absurd h2 (ne_of_lt hqp)
        · rfl
      simp [this]
    · let X : bLo n := ⟨Matrix.single p p 1, fun i j h => by
        rw [Matrix.single_apply]
        split_ifs with h'
        · obtain ⟨rfl, rfl⟩ := h'
          exact absurd (not_not.mp h) (lt_irrefl _)
        · rfl⟩
      have hs : VermaGL.unitU n p p - algebraMap ℂ (VermaGL.glU n) (lam p) =
          incLo n (UniversalEnvelopingAlgebra.ι ℂ X - algebraMap ℂ _ (lam p)) := by
        rw [map_sub, subInc_ι, AlgHom.commutes]
      change piProj n lam (u * (VermaGL.unitU n p p - algebraMap ℂ (VermaGL.glU n) (lam p))) = 0
      rw [hs, piProj_mul_incLo, map_sub, subChar_ι, AlgHom.commutes, muLo_apply]
      have : ∑ r, lam r * (X : Matrix (Fin n) (Fin n) ℂ) r r = lam p := by
        change ∑ r, lam r * (Matrix.single p p (1 : ℂ)) r r = lam p
        simp [Matrix.single_apply]
      rw [this]
      simp
  have := hle hx 1
  rwa [one_mul] at this

theorem piProj_incUp (y : UniversalEnvelopingAlgebra ℂ (nUp n)) :
    piProj n lam (incUp n y) = incUp n y := by
  have hy : y ∈ Submodule.span ℂ (Set.range (monoUp n)) := span_monoUp n trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    have h1 : incUp n (monoUp n β) = incUp n (monoUp n β) * incLo n 1 := by
      rw [map_one, mul_one]
    conv_lhs => rw [h1]
    rw [piProj_up_mul_lo, map_one, one_smul]
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, map_add, hx, hz]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **Freeness.** If `y ∈ U(𝔫⁺)` and `y · gen = 0` in `M⁻(λ)`, then `y = 0` in `U(𝔤𝔩_n)`. -/
theorem incUp_eq_zero_of_smul_gen (y : UniversalEnvelopingAlgebra ℂ (nUp n))
    (hy : incUp n y • VermaGL.gen n lam = 0) : incUp n y = 0 := by
  rw [← mk_eq_smul_gen n lam, Submodule.Quotient.mk_eq_zero] at hy
  rw [← piProj_incUp n lam y]
  exact piProj_eq_zero_of_mem n lam _ hy

end Langlands.Archimedean.GLPRV
