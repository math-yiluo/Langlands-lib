import Langlands.Stabilization.Global.HeckeProper

/-! # Proof of the proper endoscopic terms on connected Hecke spaces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical NNReal
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u

namespace HeckeDiagram

variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (D : HeckeDiagram A)

/-- With zero shift, the proper transferred form at a matching pair is the
lower residual on the target test. -/
private theorem transfer_eq (h : D.Inputs) (i : ι) (t : ℝ) (ht : 0 ≤ t)
    (c : ProperClass (A.site i).S) (f : (D.X i).D.space) (g : (D.X (A.next i c)).D.space)
    (hm : (D.M i c).Matches f g) :
    A.transferred i c t ((D.C i).extend f) = D.lower i t c g := by
  obtain ⟨j, a, b, ha, hb, hab⟩ := h.realizes i c f g hm
  have key := A.transferred_match i t (h.null i t ht) c j hab
  rw [ha, hb, h.normalized i c, NNReal.coe_zero, add_zero] at key
  exact key

/-- An inactive class has zero proper transferred value on a test of the level. -/
private theorem vanishes_of (h : D.Inputs) (i : ι) (t : ℝ) (ht : 0 ≤ t)
    (S : Finset (FinitePlace F)) (hS : (D.X i).V ⊆ S) (f : (D.X i).Level S)
    (c : ProperClass (A.site i).S) (hc : c ∉ D.active i S) :
    A.transferred i c t ((D.C i).extend (includeLevel f)) = 0 := by
  have hm : (D.M i c).Matches (includeLevel f) 0 := by
    unfold HeckeMatching.Matches
    rw [map_zero]
    exact (h.admissible i).inactive S hS f c hc
  rw [D.transfer_eq h i t ht c _ 0 hm]
  exact map_zero (D.lower i t c)

/-- The component trace minus the component residual is the finite proper sum. -/
private theorem subtract_of (h : D.Inputs) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    (D.proper i).Total ((D.C i).invariant t - D.residual i t) (D.lower i t) := by
  intro S hS f g hg
  have hx : ((D.C i).invariant t - D.residual i t) (includeLevel f) =
      A.proper i t ((D.C i).extend (includeLevel f)) := by
    simp only [LinearMap.sub_apply, HeckeComponent.invariant, HeckeDiagram.residual,
      LinearMap.comp_apply, A.residual_eq]
    ring
  have hs : HasSum (fun c : ProperClass (A.site i).S =>
      ((A.site i).S.iota c.val : ℂ) * A.transferred i c t ((D.C i).extend (includeLevel f)))
      (∑ c ∈ D.active i S,
        ((A.site i).S.iota c.val : ℂ) * A.transferred i c t ((D.C i).extend (includeLevel f))) :=
    hasSum_sum_of_ne_finset_zero fun c hc => by
      rw [D.vanishes_of h i t ht S hS f c hc, mul_zero]
  rw [hx, (A.proper_hasSum i t _).unique hs]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [D.transfer_eq h i t ht c _ _ (hg c hc)]
  rfl

/-- Every quasisplit residual admits the stable reduction, by induction on the rank. -/
private theorem reduction (h : D.Inputs) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      HeckeStage.StableReduction.{0} (D.X i) (D.residual i t) := by
  refine (measure A.rank).wf.induction
    (C := fun i => (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      HeckeStage.StableReduction.{0} (D.X i) (D.residual i t)) i ?_
  intro i ih hq
  exact HeckeStage.StableReduction.subtract (D.proper i) ((D.C i).invariant t)
    (D.residual i t) (D.R i t) (D.lower i t) (h.trace i t ht) (h.stable i hq t ht)
    (h.spherical i) (h.admissible i) (D.subtract_of h i t ht)
    fun c => ih (A.next i c) (A.decrease i c) (A.link i c).target_quasi

/-- At a nonquasisplit site the cofinal comparison kills the residual. -/
private theorem other_of (h : D.Inputs) (i : ι) (t : ℝ) (ht : 0 ≤ t)
    (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (hc : Comparison A i t) :
    D.residual i t = 0 ∧ (D.proper i).Total ((D.C i).invariant t) (D.lower i t) := by
  obtain ⟨W, hW⟩ := hc
  have he := (A.endoscopic_eq_iff_above i t W).mpr hW
  rw [A.endoscopic_other i hq] at he
  have hr : A.residual i t = 0 := by rw [A.residual_eq, he, sub_self]
  have hz : D.residual i t = 0 := by
    unfold HeckeDiagram.residual
    rw [hr, LinearMap.zero_comp]
  refine ⟨hz, ?_⟩
  have hsub := D.subtract_of h i t ht
  rwa [hz, sub_zero] at hsub

end HeckeDiagram

/-- The proper part of (3.2.3) on connected Hecke spaces at every
nonnegative radius, with the stable reductions and the nonquasisplit
comparison. -/
theorem heckeProper : HeckeProperStatement.{w,u} := by
  intro F _ _ ι A D h i t ht
  exact
    { transfer := fun c f g hm => D.transfer_eq h i t ht c f g hm
      vanishes := fun S hS f c hc => D.vanishes_of h i t ht S hS f c hc
      subtract := D.subtract_of h i t ht
      quasi := D.reduction h t ht i
      children := fun c => D.reduction h t ht (A.next i c) (A.link i c).target_quasi
      other := D.other_of h i t ht }

end Langlands.Stabilization.Global
