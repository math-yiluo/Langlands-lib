import Langlands.Endoscopy.Rigid.TransgressionProof
import Langlands.Cohomology.Profinite.Coinduced.Quotient
import Langlands.GroupTheory.CocycleExtension

/-! # Normalized continuous factor sets for local rigid extensions

Representatives for the local classes used in the Shapiro construction of
Kaletha, *Global rigid inner forms*, §3.5.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Transgression ProfiniteCohomology

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

local notation "Γ" => Gal(K/F)

/-- A continuous section taking the identity to the identity. -/
structure LocalSection (W : UExtension F K) where
  s : Γ → W.carrier
  continuous : Continuous s
  proj : ∀ σ, W.proj (s σ) = σ
  one : s 1 = 1

namespace LocalSection

variable (W : UExtension F K)

theorem nonempty : Nonempty (LocalSection W) := by
  have hclosed : IsClosed (W.proj.ker : Set W.carrier) :=
    isClosed_eq W.continuous_proj continuous_const
  obtain ⟨s, hs, hps, hs1⟩ := exists_continuous_section W.proj.ker hclosed
  let e := QuotientGroup.quotientKerEquivOfSurjective W.proj W.surjective_proj
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk W.proj.ker).continuous_iff.mpr
    W.continuous_proj
  have hi : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  refine ⟨⟨s ∘ e.symm, hs.comp hi, fun σ => ?_, ?_⟩⟩
  · change e (s (e.symm σ) : W.carrier ⧸ W.proj.ker) = σ
    rw [hps, e.apply_symm_apply]
  · rw [Function.comp_apply, map_one, hs1]

/-- A choice of normalized continuous section. -/
def ofExtension : LocalSection W := Classical.choice (nonempty W)

variable {W} (a : LocalSection W)

private theorem factor_incl (σ τ : Γ) :
    W.incl (coord W a.proj (a.s σ * a.s τ)) = a.s σ * a.s τ * (a.s (σ * τ))⁻¹ := by
  rw [incl_coord, map_mul, a.proj, a.proj]

/-- The normalized multiplicative cocycle of the section. -/
def factorSet : NormalizedTwoCocycle Γ (U F K) where
  toFun g := coord W a.proj (a.s g.1 * a.s g.2)
  normalized := by
    apply W.injective_incl
    rw [factor_incl, one_mul, a.one, map_one, one_mul, inv_one, mul_one]
  cocycle σ τ υ := by
    apply W.injective_incl
    have h := W.conj_incl (a.s σ) (coord W a.proj (a.s τ * a.s υ))
    rw [a.proj] at h
    rw [mul_comm, map_mul, map_mul, ← h]
    simp only [factor_incl, mul_assoc]
    group

theorem continuous_factorSet : Continuous a.factorSet :=
  (continuous_coord W a.continuous a.proj).comp
    ((a.continuous.comp continuous_fst).mul (a.continuous.comp continuous_snd))

theorem incl_factorSet (σ τ : Γ) :
    W.incl (a.factorSet (σ, τ)) = a.s σ * a.s τ * (a.s (σ * τ))⁻¹ := a.factor_incl σ τ

/-- The difference between two sections, in the coordinates of the second. -/
def change (b : LocalSection W) : Γ → U F K := coord W b.proj ∘ a.s

theorem continuous_change (b : LocalSection W) : Continuous (a.change b) :=
  (continuous_coord W b.continuous b.proj).comp a.continuous

theorem change_spec (b : LocalSection W) (σ τ : Γ) :
    a.factorSet (σ, τ) * a.change b (σ * τ) =
      a.change b σ * (σ • a.change b τ) * b.factorSet (σ, τ) := by
  have h := coord_mul W b.proj (ξ := fun x y => b.factorSet (x, y)) b.incl_factorSet
    (a.s σ) (a.s τ)
  rw [a.proj, a.proj] at h
  refine Eq.trans ?_ h
  apply W.injective_incl
  rw [map_mul, incl_factorSet, change, Function.comp_apply, incl_coord, incl_coord, map_mul,
    a.proj, a.proj, a.proj]
  group

end LocalSection

end Langlands.Endoscopy.Rigid.Global
