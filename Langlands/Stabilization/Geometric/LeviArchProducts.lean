import Langlands.Stabilization.Geometric.LeviProductHecke

/-! # Smoothness and compact types before restriction to a height fibre -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj ContDiff Pointwise

universe u

namespace Langlands.Stabilization.Geometric.GeometricTests

attribute [local instance] Component.pointTopology partTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
  {V : Finset (Place F)} {W : GlobalCentralTorus M} {ζ : W.Character}
  {K : ArchCompact W V} {j : M.Indices V}

/-- An archimedean matrix coordinate on the whole component. -/
def ProductEntry (c : M.ComponentPoints V j → ℂ) : Prop :=
  ∃ (w : InfinitePlace F) (hw : Sum.inl w ∈ V),
    let v : V := ⟨.inl w, hw⟩
    let A := (M.localGroup v.val).component (j v)
    ∃ (a : A.points) (n : ℕ) (ρ : MatrixRepresentation A.G (Fin n)) (r s : Fin n),
      ∀ x : M.ComponentPoints V j, c x = NumberField.InfinitePlace.Completion.extensionEmbedding w
        ((ρ.rationalMatrix (a * x v) : Matrix (Fin n) (Fin n) (AtPlace F v.val)) r s)

def SmoothProduct (f : M.ComponentPoints V j → ℂ) : Prop :=
  ∀ x, ∃ (I : Type) (_ : Fintype I) (c : I → M.ComponentPoints V j → ℂ)
    (φ : (I → ℂ) → ℂ), (∀ i, ProductEntry (c i)) ∧ ContDiff ℝ ∞ φ ∧
    ∀ᶠ y in 𝓝 x, f y = φ (fun i => c i y)

variable {f g : M.ComponentPoints V j → ℂ}

theorem SmoothProduct.const (a : ℂ) : SmoothProduct (j := j) (fun _ => a) :=
  fun _ => ⟨Empty, inferInstance, Empty.elim, fun _ => a, fun i => i.elim, contDiff_const,
    Eventually.of_forall (fun _ => rfl)⟩

theorem SmoothProduct.combine (hf : SmoothProduct f) (hg : SmoothProduct g)
    (b : ℂ → ℂ → ℂ) (h : ContDiff ℝ ∞ (Function.uncurry b)) :
    SmoothProduct (fun x => b (f x) (g x)) := by
  intro x
  obtain ⟨I, hI, c, φ, hc, hφ, he⟩ := hf x
  obtain ⟨J, hJ, d, ψ, hd, hψ, he'⟩ := hg x
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d,
    fun z => b (φ (fun i => z (.inl i))) (ψ (fun i => z (.inr i))), ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hc i
    · exact hd i
  · have h₁ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : I => z (.inl i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inl i)
    have h₂ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : J => z (.inr i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inr i)
    exact h.comp ((hφ.comp h₁).prodMk (hψ.comp h₂))
  · filter_upwards [he, he'] with y hy hy' using congrArg₂ b hy hy'

/-- Finite dimensionality of the space of all two-sided archimedean translates. -/
def ArchCompact.ProductFinite (K : ArchCompact W V) (f : M.ComponentPoints V j → ℂ) : Prop :=
  ∃ E : Submodule ℂ (M.ComponentPoints V j → ℂ), E.FG ∧
    ∀ p : K.group j × K.group j, (fun x => f (p.1.val.val * x * p.2.val.val)) ∈ E

theorem ArchCompact.productFinite_const (K : ArchCompact W V) (a : ℂ) :
    K.ProductFinite (j := j) (fun _ => a) :=
  ⟨Submodule.span ℂ {fun _ => a}, Submodule.fg_span_singleton _,
    fun _ => Submodule.subset_span (Set.mem_singleton _)⟩

/-- Uniform regularity in the archimedean directions on one component. -/
def ArchCompact.regular (K : ArchCompact W V) (j : M.Indices V) :
    Submodule ℂ (M.ComponentPoints V j → ℂ) where
  carrier := {f | SmoothProduct f ∧ K.ProductFinite f}
  zero_mem' := ⟨SmoothProduct.const 0, K.productFinite_const 0⟩
  add_mem' := by
    rintro f g ⟨hf,E,hE,he⟩ ⟨hg,D,hD,hd⟩
    exact ⟨hf.combine hg (· + ·) (contDiff_fst.add contDiff_snd),
      E ⊔ D, hE.sup hD, fun p => Submodule.add_mem_sup (he p) (hd p)⟩
  smul_mem' := by
    rintro a f ⟨hf,E,hE,he⟩
    exact ⟨(SmoothProduct.const a).combine hf (· * ·) (contDiff_fst.mul contDiff_snd),
      E, hE, fun p => E.smul_mem a (he p)⟩

theorem ArchCompact.regular_mul (hf : f ∈ K.regular j) (hg : g ∈ K.regular j) :
    f * g ∈ K.regular j := by
  obtain ⟨hf,E,hE,he⟩ := hf
  obtain ⟨hg,D,hD,hd⟩ := hg
  exact ⟨hf.combine hg (· * ·) (contDiff_fst.mul contDiff_snd),
    E * D, hE.mul hD, fun p => Submodule.mul_mem_mul (he p) (hd p)⟩

theorem ArchCompact.regular_prod (K : ArchCompact W V) (j : M.Indices V)
    (f : ∀ w : V, ((M.localGroup w.val).component (j w)).points → ℂ)
    (hf : ∀ w, (fun x : M.ComponentPoints V j => f w (x w)) ∈ K.regular j) :
    (fun x => ∏ w, f w (x w)) ∈ K.regular j := by
  have he : (fun x : M.ComponentPoints V j => ∏ w, f w (x w)) =
      ∏ w : V, fun x : M.ComponentPoints V j => f w (x w) := by
    funext x
    rw [Finset.prod_apply]
  rw [he]
  exact Finset.prod_induction _ (· ∈ K.regular j) (fun _ _ => ArchCompact.regular_mul)
    ⟨SmoothProduct.const 1, K.productFinite_const 1⟩ (fun w _ => hf w)

theorem ArchCompact.regular_finite (K : ArchCompact W V) (j : M.Indices V)
    (v : FinitePlace F) (hv : Sum.inr v ∈ V)
    {f : ((M.localGroup (.inr v)).component (j ⟨.inr v, hv⟩)).points → ℂ}
    (h : IsLocallyConstant f) :
    (fun x : M.ComponentPoints V j => f (x ⟨.inr v, hv⟩)) ∈ K.regular j := by
  let w : V := ⟨.inr v, hv⟩
  let g := fun x : M.ComponentPoints V j => f (x w)
  refine ⟨?_, Submodule.span ℂ {g}, Submodule.fg_span_singleton _, ?_⟩
  · intro x
    exact ⟨Empty, inferInstance, Empty.elim, fun _ => f (x w), fun i => i.elim, contDiff_const,
      ((continuous_apply w).tendsto x).eventually (h.eventually_eq (x w))⟩
  · intro p
    change (fun x : M.ComponentPoints V j => f (p.1.val.val w * x w * p.2.val.val w)) ∈ _
    simp only [w, K.infinity j p.1 v hv, K.infinity j p.2 v hv, one_mul, mul_one]
    exact Submodule.subset_span (Set.mem_singleton g)

theorem HeckeFactor.regular (j : M.Indices V) {w : V}
    {f : (M.localGroup w.val).toMultipleGroup.points → ℂ} (h : HeckeFactor ζ K w f) :
    (fun x : M.ComponentPoints V j => f ⟨j w, x w⟩) ∈ K.regular j := by
  rcases w with ⟨a | a, ha⟩
  · let b : V := ⟨.inl a, ha⟩
    obtain ⟨E, hE, he⟩ := h.compact rfl j
    let L : (((M.localGroup b.val).component (j b)).points → ℂ) →ₗ[ℂ]
        (M.ComponentPoints V j → ℂ) := LinearMap.pi fun x => LinearMap.proj (x b)
    refine ⟨?_, E.map L, hE.map L, fun p => ⟨_, he p, rfl⟩⟩
    intro x
    obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := h.smooth (j b) (x b)
    refine ⟨I, hI, fun i y => c i (y b), φ, ?_, hφ,
      ((continuous_apply b).tendsto x).eventually hf⟩
    intro i
    obtain ⟨t, n, ρ, r, s, ht⟩ := hc i
    exact ⟨a, ha, t, n, ρ, r, s, fun y => ht (y b)⟩
  · exact K.regular_finite j a ha (f := fun y => f ⟨j ⟨.inr a, ha⟩, y⟩)
      ((IsLocallyConstant.iff_eventually_eq _).mpr (h.smooth (j ⟨.inr a, ha⟩)))

theorem ArchCompact.regular_restrict {g : M.Points V → ℂ}
    (hg : ∀ j : M.Indices V, (fun x => g ⟨j, x⟩) ∈ K.regular j) :
    SmoothOnDomain W V (g ∘ forgetHeight W V) ∧ K.FiniteType (g ∘ forgetHeight W V) := by
  constructor
  · intro j x
    obtain ⟨I, hI, c, φ, hc, hφ, he⟩ := (hg j).1 x.val
    refine ⟨I, hI, fun k y => c k y.val, φ, ?_, hφ,
      (continuous_subtype_val.tendsto x).eventually he⟩
    intro k
    obtain ⟨a, ha, t, n, ρ, r, s, ht⟩ := hc k
    exact ⟨a, ha, t, n, ρ, r, s, fun y => ht y.val⟩
  · rw [K.finiteType_iff]
    intro j
    obtain ⟨E, hE, he⟩ := (hg j).2
    let R : (M.ComponentPoints V j → ℂ) →ₗ[ℂ] (W.domain V j → ℂ) :=
      LinearMap.pi fun y => LinearMap.proj y.val
    exact ⟨E.map R, hE.map R, fun p => ⟨_, he p, rfl⟩⟩

end Langlands.Stabilization.Geometric.GeometricTests
