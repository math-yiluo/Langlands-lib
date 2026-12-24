import Langlands.Stabilization.Geometric.LeviProductSupport
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Hecke conditions for single-place products -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj ContDiff Pointwise

universe u t

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {K : ArchCompact W V} {m : GlobalLeviEmbedding M G}
    {H : V → Type t} [∀ w, AddCommGroup (H w)] [∀ w, Module ℂ (H w)]

namespace GeometricTests

theorem SmoothOnDomain.mul {f g : W.Domain V → ℂ} (hf : SmoothOnDomain W V f)
    (hg : SmoothOnDomain W V g) : SmoothOnDomain W V (f * g) := by
  intro j x
  obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := hf j x
  obtain ⟨J, hJ, d, ψ, hd, hψ, hg⟩ := hg j x
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d,
    fun z => φ (fun i => z (.inl i)) * ψ (fun i => z (.inr i)), ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hc i
    · exact hd i
  · have h₁ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : I => z (.inl i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inl i)
    have h₂ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : J => z (.inr i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inr i)
    exact (hφ.comp h₁).mul (hψ.comp h₂)
  · filter_upwards [hf, hg] with y hy hz using congrArg₂ (· * ·) hy hz

theorem ArchCompact.FiniteType.mul {f g : W.Domain V → ℂ} (hf : K.FiniteType f)
    (hg : K.FiniteType g) : K.FiniteType (f * g) := by
  intro j
  obtain ⟨E, hE, he⟩ := hf j
  obtain ⟨D, hD, hd⟩ := hg j
  exact ⟨E * D, hE.mul hD, fun x => Submodule.mul_mem_mul (he x) (hd x)⟩

/-- Smoothness in local matrix entries at infinity, local constancy at
finite places, component by component. -/
def SmoothFactor (M : GlobalKGroup F) :
    ∀ v, ((M.localGroup v).toMultipleGroup.points → ℂ) → Prop
  | .inl w, f => ∀ (i : (M.localGroup (.inl w)).Index),
    let A := (M.localGroup (.inl w)).component i
    ∀ x : A.points, ∃ (I : Type) (_ : Fintype I)
        (c : I → A.points → ℂ) (φ : (I → ℂ) → ℂ),
      (∀ k, ∃ (a : A.points) (n : ℕ) (ρ : MatrixRepresentation A.G (Fin n)) (r s : Fin n),
        ∀ y, c k y = NumberField.InfinitePlace.Completion.extensionEmbedding w
          ((ρ.rationalMatrix (a * y) : Matrix (Fin n) (Fin n) (AtPlace F (.inl w))) r s)) ∧
      ContDiff ℝ ∞ φ ∧ ∀ᶠ y in 𝓝 x, f ⟨i, y⟩ = φ (fun k => c k y)
  | .inr w, f => ∀ (i : (M.localGroup (.inr w)).Index)
    (x : ((M.localGroup (.inr w)).component i).points), ∀ᶠ y in 𝓝 x, f ⟨i, y⟩ = f ⟨i, x⟩

/-- Conditions on one local function. At an infinite place the translate
bound uses the projected maximal compact, acting on the full local component. -/
structure HeckeFactor (ζ : W.Character) (K : ArchCompact W V) (w : V)
    (f : (M.localGroup w.val).toMultipleGroup.points → ℂ) : Prop where
  central : ∀ i (x : ((M.localGroup w.val).component i).points) (z : W.LocalPoints w.val),
    f ⟨i, rationalPoints.map ((W.localTorus w.val).embed i) z * x⟩ =
      (ζ.localCharacter w.val z : ℂ)⁻¹ * f ⟨i, x⟩
  smooth : SmoothFactor M w.val f
  compact : w.val.isLeft → ∀ j : M.Indices V,
    ∃ E : Submodule ℂ (((M.localGroup w.val).component (j w)).points → ℂ), E.FG ∧
      ∀ p : K.group j × K.group j,
        (fun y => f ⟨j w, p.1.val.val w * y * p.2.val.val w⟩) ∈ E

namespace HeckeFactor

variable {w : V} {f : (M.localGroup w.val).toMultipleGroup.points → ℂ}

theorem smooth_pull (h : HeckeFactor ζ K w f) :
    SmoothOnDomain W V (fun x => f ⟨x.1 w, x.2.val w⟩) := by
  intro j x
  have hc : Continuous (fun y : W.domain V j => y.val w) :=
    (continuous_apply w).comp continuous_subtype_val
  rcases w with ⟨a | a, ha⟩
  · let b : V := ⟨.inl a, ha⟩
    obtain ⟨I, hI, c, φ, he, hφ, hf⟩ := h.smooth (j b) (x.val b)
    refine ⟨I, hI, fun i y => c i (y.val b), φ, ?_, hφ, (hc.tendsto x).eventually hf⟩
    intro i
    obtain ⟨t, n, ρ, r, s, ht⟩ := he i
    exact ⟨a, ha, t, n, ρ, r, s, fun y => ht (y.val b)⟩
  · let b : V := ⟨.inr a, ha⟩
    exact ⟨Empty, inferInstance, Empty.elim, fun _ => f ⟨j b, x.val b⟩,
      fun i => i.elim, contDiff_const, (hc.tendsto x).eventually (h.smooth (j b) (x.val b))⟩

theorem finite_pull (h : HeckeFactor ζ K w f) :
    K.FiniteType (fun x => f ⟨x.1 w, x.2.val w⟩) := by
  rw [K.finiteType_iff]
  intro j
  rcases w with ⟨a | a, ha⟩
  · let b : V := ⟨.inl a, ha⟩
    obtain ⟨E, hE, he⟩ := h.compact rfl j
    let L : (((M.localGroup b.val).component (j b)).points → ℂ) →ₗ[ℂ] (W.domain V j → ℂ) :=
      LinearMap.pi fun x => LinearMap.proj (x.val b)
    exact ⟨E.map L, hE.map L, fun p => ⟨_, he p, rfl⟩⟩
  · let b : V := ⟨.inr a, ha⟩
    let g := fun x : W.domain V j => f ⟨j b, x.val b⟩
    refine ⟨Submodule.span ℂ {g}, Submodule.fg_span_singleton _, fun p => ?_⟩
    change (fun x : W.domain V j => f ⟨j b, p.1.val.val b * x.val b * p.2.val.val b⟩) ∈ _
    simp only [b, K.infinity j p.1 a ha, K.infinity j p.2 a ha, one_mul, mul_one]
    exact Submodule.subset_span (Set.mem_singleton g)

end HeckeFactor

end GeometricTests

namespace LeviProductBounds

variable {v : V} {r : ∀ w : V, H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)}
    (h : LeviProductBounds m W v r) (c : m.Center Z W)
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hW : ∀ j z, W.embedAt V j z ∈ W.domain V j)

include h c in
/-- The product is a Hecke test on the Levi when every factor has the
local regularity and transformation properties. -/
theorem mem_hecke (f : ∀ w, H w) (hf : ∀ w, HeckeFactor ζ K w (r w (f w))) :
    domainProduct (fun w => pullFactor W w (r w)) f ∈ (hecke ζ V harch hW K).space := by
  have he : domainProduct (fun w => pullFactor W w (r w)) f =
      ∏ w : V, pullFactor W w (r w) (f w) := by
    ext x
    rw [domainProduct_apply, Finset.prod_apply]
  refine ⟨?_, ?_, h.compactSupport c f, ?_⟩
  · intro j x z
    change (∏ w : V, r w (f w) ⟨j w,
      rationalPoints.map ((W.localTorus w.val).embed (j w)) (z w) * x.val w⟩) =
      ((∏ w : V, ζ.localCharacter w.val (z w) : ℂˣ) : ℂ)⁻¹ *
        ∏ w : V, r w (f w) ⟨j w, x.val w⟩
    rw [Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hf w).central _ _ _
  · rw [he]
    refine Finset.prod_induction _ (SmoothOnDomain W V)
      (fun _ _ => SmoothOnDomain.mul) ?_ (fun w _ => (hf w).smooth_pull)
    exact fun _ _ => ⟨Empty, inferInstance, Empty.elim, fun _ => 1, fun i => i.elim,
      contDiff_const, Eventually.of_forall (fun _ => rfl)⟩
  · rw [he]
    refine Finset.prod_induction _ K.FiniteType
      (fun _ _ => ArchCompact.FiniteType.mul) ?_ (fun w _ => (hf w).finite_pull)
    exact fun j => ⟨Submodule.span ℂ {1}, Submodule.fg_span_singleton _,
      fun _ => Submodule.subset_span (Set.mem_singleton _)⟩

/-- Assemble the family used for compact replacement. Local regularity at
the exceptional place need only be supplied on the compact subspace. -/
def heightDomainProducts {Γ : V → Type*}
    (cusp : ∀ w, Submodule ℂ (H w)) (o : ∀ w, H w →ₗ[ℂ] (Γ w → ℂ))
    (C : Submodule ℂ (H v)) (cut : HeightDomainCut W V (pullFactor W v (r v)) (o v) C)
    (hv : ∀ f ∈ C, HeckeFactor ζ K v (r v f))
    (ho : ∀ w, w ≠ v → ∀ f, HeckeFactor ζ K w (r w f)) :
    HeightDomainProducts (hecke ζ V harch hW K) Γ v where
  H := H
  cusp := cusp
  r w := pullFactor W w (r w)
  o := o
  C := C
  cut := cut
  support := h.compactSupport c
  compactMem f hf := h.mem_hecke c harch hW f (by
    intro w
    by_cases he : w = v
    · subst w
      exact hv _ hf
    · exact ho w he _)

end LeviProductBounds

end Langlands.Stabilization.Geometric
