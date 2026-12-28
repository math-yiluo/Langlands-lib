import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Jacquet.IwahoriContraction
import Langlands.Representation.Smooth.FixedVectors.Detection
import Langlands.Representation.Compact.ProjectionProof

/-! # A common compact open level in smooth induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Induction
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
universe g r s
variable {G : Type g} [Group G] [TopologicalSpace G]

/-- The upper and Levi subgroups lie in the inducing subgroup. Arbitrarily
small Levi levels admit Iwahori factorizations with contraction. -/
structure InductionBasis (P N M X : Subgroup G) : Prop where
  upper : N ≤ P
  levi : M ≤ P
  normalizes : M ≤ Subgroup.normalizer N
  basis : Jacquet.HasIwahoriContractionBasis N M X

namespace InductionBasis
variable [IsTopologicalGroup G] {P N M X : Subgroup G}
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]

private theorem fixed_of_constant (ρ : Representation ℂ G V) (hs : IsSmooth ρ)
    (K : OpenSubgroup G) (hc : IsCompact (K : Set G))
    (S : Subrepresentation ρ) (v : V) (hv : v ∈ S) (e : V →ₗ[ℂ] W) (w : W) (hw : w ≠ 0)
    (he : ∀ k : K, e (ρ k.val v) = w) :
    ∃ y : V, y ∈ S ∧ y ∈ fixedVectors ρ K.toSubgroup ∧ y ≠ 0 := by
  let τ := ρ.comp K.toSubgroup.subtype
  let : Finite (Compact.orbit τ v) := Compact.finite_orbit_of_smooth ρ hs K hc v
  let := Fintype.ofFinite (Compact.orbit τ v)
  refine ⟨Compact.orbitMean τ v,?_,Compact.orbitMean_invariant τ v,?_⟩
  · rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean]
    apply S.toSubmodule.smul_mem
    apply S.toSubmodule.sum_mem
    intro x _
    obtain ⟨k,hk⟩ := x.property
    rw [← hk]
    exact S.apply_mem_toSubmodule k.val hv
  · have hx (x : Compact.orbit τ v) : e x.val = w := by
      obtain ⟨k,hk⟩ := x.property
      rw [← hk]
      exact he k
    have hcard : (Fintype.card (Compact.orbit τ v) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h : e (Compact.orbitMean τ v) = w := by
      rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean, map_smul, map_sum]
      simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hcard, one_smul]
    exact fun hz => hw (h.symm.trans (by rw [hz,map_zero]))

variable {σ : Representation ℂ P V}

private def atPoint (P : Subgroup G) (σ : Representation ℂ P V) (x : G) :
    SmoothFunctions P σ →ₗ[ℂ] V where
  toFun f := eval P σ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at the identity maps every nonzero subrepresentation onto
an irreducible inducing space. -/
theorem evaluation (hi : σ.IsIrreducible) (S : Subrepresentation (smoothInduced P σ))
    (hne : S ≠ ⊥) (v : V) : ∃ f ∈ S, eval P σ f 1 = v := by
  let T : Subrepresentation σ :=
    { toSubmodule := S.toSubmodule.map (atPoint P σ 1)
      apply_mem_toSubmodule := by
        rintro p _ ⟨f,hf,rfl⟩
        refine ⟨smoothInduced P σ p.val f, S.apply_mem_toSubmodule p.val hf, ?_⟩
        change eval P σ f (1 * p.val) = σ p (eval P σ f 1)
        rw [one_mul, ← eval_covariant, mul_one] }
  rcases eq_bot_or_eq_top T with h|h
  · exfalso
    apply hne
    apply bot_unique
    intro f hf
    change f = 0
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have hy : atPoint P σ 1 (smoothInduced P σ y f) ∈ T :=
      ⟨_, S.apply_mem_toSubmodule y hf, rfl⟩
    rw [h] at hy
    change eval P σ f (1 * y) = 0 at hy
    rw [one_mul] at hy
    exact hy
  · have hv : v ∈ T := by rw [h]; exact Submodule.mem_top
    exact hv

variable (B : InductionBasis P N M X)
include B

/-- A single compact open subgroup detects every nonzero subrepresentation. -/
theorem detects (hi : σ.IsIrreducible) (hs : IsSmooth σ)
    (hn : ∀ p : P, p.val ∈ N → ∀ v, σ p v = v) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∀ S : Subrepresentation (smoothInduced P σ), S ≠ ⊥ →
        ∃ f ∈ S, f ∈ fixedVectors (smoothInduced P σ) K.toSubgroup ∧ f ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    ext w
    simp [h w]
  obtain ⟨L,hL⟩ := hs v
  have hcont : Continuous (Subgroup.inclusion B.levi) :=
    continuous_subtype_val.subtype_mk _
  obtain ⟨K,hK,hle,g,hg⟩ := B.basis (OpenSubgroup.comap _ hcont L)
  refine ⟨K,hK,?_⟩
  intro S hne
  obtain ⟨f,hf,hfv⟩ := evaluation hi S hne v
  obtain ⟨U,hU⟩ := smoothInduced_smooth P σ f
  obtain ⟨s,hc⟩ := hg.contract U
  refine fixed_of_constant _ (smoothInduced_smooth P σ) K hK S _
    (S.apply_mem_toSubmodule (g ^ s) hf) (atPoint P σ (g ^ s)⁻¹) v hv ?_
  intro k
  change eval P σ f (((g ^ s)⁻¹ * k.val) * g ^ s) = v
  obtain ⟨l,hl,m,hm,n,hn',he⟩ := hg.factor k.val⁻¹ (K.inv_mem k.property)
  have hnM : (g ^ s)⁻¹ ∈ Subgroup.normalizer N :=
    inv_mem (pow_mem (B.normalizes hg.mem_levi) s)
  have hnN : (g ^ s)⁻¹ * n⁻¹ * g ^ s ∈ N := by
    simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp hnM n⁻¹).mp (N.inv_mem hn'.2)
  have hmM := hg.levi_pow s m⁻¹ ((K.toSubgroup ⊓ M).inv_mem hm)
  have hlU := hc l⁻¹ ((K.toSubgroup ⊓ X).inv_mem hl)
  let a : P := ⟨_,B.upper hnN⟩
  let b : P := ⟨_,B.levi hmM.2⟩
  let c : U.toSubgroup := ⟨_,hlU⟩
  have hb : b ∈ L := hle (show (⟨_,hmM.2⟩ : M) ∈ K.toSubgroup.comap M.subtype from hmM.1)
  have eq : (g ^ s)⁻¹ * k.val * g ^ s = a.val * (b.val * (1 * c.val)) := by
    change _ = ((g ^ s)⁻¹ * n⁻¹ * g ^ s) *
      (((g ^ s)⁻¹ * m⁻¹ * g ^ s) * (1 * ((g ^ s)⁻¹ * l⁻¹ * g ^ s)))
    rw [show k.val = (l * m * n)⁻¹ by rw [← he, inv_inv]]
    group
  rw [eq,eval_covariant,eval_covariant,eval_mul_of_mem_fixedVectors P σ _ hU c 1,
    hfv,hn a hnN]
  exact hL ⟨b,hb⟩

/-- Admissibility and semisimplicity turn detection into finite generation. -/
theorem finite (hi : σ.IsIrreducible) (hs : IsSmooth σ)
    (hn : ∀ p : P, p.val ∈ N → ∀ v, σ p v = v)
    (ha : IsAdmissible (smoothInduced P σ))
    (hss : (smoothInduced P σ).IsSemisimpleRepresentation) :
    Module.Finite (MonoidAlgebra ℂ G) (smoothInduced P σ).asModule := by
  obtain ⟨K,_,h⟩ := B.detects hi hs hn
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (ha.2 K)
  let ρ := smoothInduced P σ
  let y : Finset ρ.asModule := s.image ρ.asModuleEquiv.symm
  refine ⟨⟨y,?_⟩⟩
  let T := Subrepresentation.ofSubmodule' (ρ := ρ)
    (Submodule.span (MonoidAlgebra ℂ G) (y : Set ρ.asModule))
  have hle : fixedVectors ρ K.toSubgroup ≤ T.toSubmodule := by
    rw [← hs,Submodule.span_le]
    intro f hf
    change ρ.asModuleEquiv.symm f ∈ Submodule.span (MonoidAlgebra ℂ G) (y : Set ρ.asModule)
    apply Submodule.subset_span
    exact Finset.mem_image_of_mem ρ.asModuleEquiv.symm (show f ∈ s from hf)
  have ht := eq_top_of_fixedVectors_le_of_semisimple ρ K.toSubgroup (fun S hS => h S hS.1) T hle
  exact congrArg Subrepresentation.asSubmodule ht

end InductionBasis
end Langlands.Endoscopy.Classification
