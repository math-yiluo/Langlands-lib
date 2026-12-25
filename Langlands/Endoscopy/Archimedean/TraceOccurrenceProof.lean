import Langlands.Endoscopy.Archimedean.TraceOccurrence
import Langlands.Endoscopy.Archimedean.CompactOrbitsProof
import Langlands.Analysis.OperatorTraceProof

/-! # From an integrated twisted character to a compact constituent -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open FiniteVectors

universe u v w r
variable {A : Tests.{u,v}} {ω : A.G →* ℂ}

theorem height_on_compact {n : ℕ} (H : Height A.twist n) (k : A.K) :
    H.group k.val = 0 := by
  obtain ⟨g, hg, hm⟩ := A.compact.exists_isMaxOn ⟨1, A.K.one_mem⟩ H.continuous.norm.continuousOn
  have h : ‖H.group (g * g)‖ ≤ ‖H.group g‖ := hm (A.K.mul_mem hg hg)
  rw [H.mul, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hk : ‖H.group k.val‖ ≤ ‖H.group g‖ := hm k.property
  exact norm_le_zero_iff.mp (by linarith)

theorem twist_compactAction {n : ℕ} (π : OmegaRepresentation.{u,v,w} A.twist ω)
    (H : Height A.twist n) (z : PW.Parameter n) :
    compactAction (A := A) (π.modify (H.twist ω z)) = compactAction (A := A) π := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro x
  change Height.exponential z (H.group k.val) • π.ordinary.action k.val x =
    π.ordinary.action k.val x
  rw [height_on_compact (A := A)]
  simp [Height.exponential]

private theorem occurs_of_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ A.K V} {Ω : Set A.Types} {v : V}
    (hv : v ∈ typeSum ρ Ω) (hne : v ≠ 0) : ∃ τ ∈ Ω, Occurs (A := A) τ ρ := by
  by_contra h
  have hb : typeSum ρ Ω ≤ ⊥ := by
    refine typeSum_le fun τ hτ F x => ?_
    have := τ.irreducible
    rcases Representation.IsIrreducible.injective_or_eq_zero F with hinj | hzero
    · exact (h ⟨τ, hτ, F, hinj⟩).elim
    · rw [hzero]
      exact Submodule.zero_mem _
  exact hne ((Submodule.mem_bot ℂ).mp (hb hv))

section Integral

variable [MeasurableSpace A.G] [BorelSpace A.G]
  (ν : Measure (⊤ : Subgroup A.G)) [ν.IsMulLeftInvariant]
  (δ : A.X) (π : HilbertRepresentation.{u,w} A.G) (x : π.Space)

private theorem translate_integrable {f : A.X → ℂ}
    (hf : Integrable (fun g : (⊤ : Subgroup A.G) =>
      f (A.twist.left g.val δ) • π.action g.val x) ν) (k : A.K) :
    Integrable (fun g : (⊤ : Subgroup A.G) =>
      (A.left k f) (A.twist.left g.val δ) • π.action g.val x) ν := by
  let k' : (⊤ : Subgroup A.G) := ⟨k.val, Subgroup.mem_top _⟩
  have h := (π.action k.val).integrable_comp
    ((measurePreserving_mul_left ν k'⁻¹).integrable_comp_of_integrable hf)
  refine h.congr (ae_of_all _ fun g => ?_)
  change π.action k.val (f (A.twist.left (k.val⁻¹ * g.val) δ) •
      π.action (k.val⁻¹ * g.val) x) =
    f (A.twist.left k.val⁻¹ (A.twist.left g.val δ)) • π.action g.val x
  rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left,
    A.twist.mul_left]

private theorem integral_intertwiner {f : A.X → ℂ}
    (hf : Integrable (fun g : (⊤ : Subgroup A.G) =>
      f (A.twist.left g.val δ) • π.action g.val x) ν) :
    ∃ F : (orbitSubrepresentation A.left f).toRepresentation.IntertwiningMap
        (show Representation ℂ A.K π.Space from π.toFrechet.linearRepresentation.comp A.K.subtype),
      F ⟨f, self_mem_orbitSpan A.left f⟩ =
        ∫ g : (⊤ : Subgroup A.G), f (A.twist.left g.val δ) • π.action g.val x ∂ν := by
  let S := orbitSubrepresentation A.left f
  have hint (φ : S.toSubmodule) : Integrable (fun g : (⊤ : Subgroup A.G) =>
      φ.val (A.twist.left g.val δ) • π.action g.val x) ν := by
    obtain ⟨φ, hφ⟩ := φ
    change φ ∈ Submodule.span ℂ (Set.range fun k => A.left k f) at hφ
    change Integrable (fun g : (⊤ : Subgroup A.G) =>
      φ (A.twist.left g.val δ) • π.action g.val x) ν
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨k, rfl⟩ := hφ
      exact translate_integrable (A := A) ν δ π x hf k
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      simp only [Pi.add_apply, add_smul]
      exact h₁.add h₂
    | smul c _ _ h =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
      exact h.smul c
  let L : S.toSubmodule →ₗ[ℂ] π.Space :=
    { toFun := fun φ => ∫ g : (⊤ : Subgroup A.G),
        φ.val (A.twist.left g.val δ) • π.action g.val x ∂ν
      map_add' := fun φ ψ => by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  refine ⟨{ toLinearMap := L, isIntertwining' := ?_ }, rfl⟩
  intro k
  apply LinearMap.ext
  intro φ
  let k' : (⊤ : Subgroup A.G) := ⟨k.val, Subgroup.mem_top _⟩
  change ∫ g : (⊤ : Subgroup A.G),
      φ.val (A.twist.left k.val⁻¹ (A.twist.left g.val δ)) • π.action g.val x ∂ν =
    π.action k.val (∫ g : (⊤ : Subgroup A.G),
      φ.val (A.twist.left g.val δ) • π.action g.val x ∂ν)
  rw [← integral_mul_left_eq_self _ k', ← (π.action k.val).integral_comp_comm (hint φ)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp [k', ← A.twist.mul_left, map_smul, map_mul]

end Integral

variable [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
  (μ : Measure A.G) [μ.IsMulLeftInvariant]

theorem trace_detects (π : OmegaRepresentation.{u,v,w} A.twist ω) (Ω : Set A.Types)
    (f : A.test) (c : ℂ) (hf : f.val ∈ typeSum A.left Ω)
    (ht : π.HasTrace δ μ f.val c) (hc : c ≠ 0) :
    ∃ τ ∈ Ω, Occurs (A := A) τ (compactAction (A := A) π) := by
  let ν : Measure (⊤ : Subgroup A.G) := μ.comap Subtype.val
  have : ν.IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap μ
    (f := (⊤ : Subgroup A.G).subtype) (MeasurableEmbedding.subtype_coe (by simp))
  obtain ⟨T, _, rfl, hT⟩ := ht
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    have he : T = 0 := ContinuousLinearMap.ext h
    exact hc (he.symm ▸ operatorTrace_zero)
  obtain ⟨F, hF⟩ := integral_intertwiner (A := A) (f := f.val) ν δ π.ordinary (π.op δ x)
    (hT x).1
  have hu := (mem_typeSum_iff A.left Ω f.val).mp hf
  unfold HasCyclicTypes at hu
  have hv : (⟨f.val, self_mem_orbitSpan A.left f.val⟩ :
      (orbitSubrepresentation A.left f.val).toSubmodule) ∈
      typeSum (orbitSubrepresentation A.left f.val).toRepresentation Ω := by
    rw [hu]
    exact Submodule.mem_top
  apply occurs_of_mem (A := A) (map_typeSum F hv)
  rw [hF]
  exact (hT x).2 ▸ hx

theorem traceOccurrence : TraceOccurrenceStatement := by
  intro A _ _ δ μ _ ω
  refine ⟨fun _ => height_on_compact (A := A), trace_detects (A := A) δ μ, ?_⟩
  intro D C expand fin
  let occurs := fun τ => (fin τ).toFinset
  have mem (τ : A.Types) l : l ∈ occurs τ ↔ Occurs (A := A) τ (C l).action :=
    (fin τ).mem_toFinset
  have det (Ω : Finset A.Types) (f : A.test) (hf : f.val ∈ A.leftPart Ω)
      (y : D.Point) (hy : D.transform f y ≠ 0) : ∃ τ ∈ Ω, D.label y ∈ occurs τ := by
    by_contra hn
    apply hy
    refine Submodule.span_induction (p := fun t _ => t f = 0) ?_ rfl ?_ ?_ (expand y)
    · rintro t ⟨π, i, hi, n, H, z, ht⟩
      by_contra h
      obtain ⟨τ, hτ, hocc⟩ := trace_detects (A := A) δ μ (π.modify (H.twist ω z))
        ↑Ω f (t f) hf (ht f) h
      rw [twist_compactAction (A := A)] at hocc
      obtain ⟨j, hj⟩ := hocc
      exact hn ⟨τ, hτ, (mem _ _).mpr ⟨i.comp j, hi.comp hj⟩⟩
    · intro t s _ _ ht hs
      simp [ht, hs]
    · intro c t _ ht
      simp [ht]
  refine ⟨occurs, mem, det, fun Ω => ⟨Ω.biUnion occurs, ?_⟩⟩
  intro f hf y hy
  by_contra h
  exact hy (Finset.mem_biUnion.mpr (det Ω f hf y h))

end Langlands.Endoscopy.Archimedean.CompactTransfer
