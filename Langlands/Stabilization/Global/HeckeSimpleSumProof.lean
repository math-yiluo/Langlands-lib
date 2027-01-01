import Langlands.Stabilization.Global.HeckeSimpleSum
import Langlands.Stabilization.Global.HeckeDeterminantProof

/-! # Omitting simple data on a common Hecke family

Compute the omitted sum first as the difference between the ambient component
and the retained sum, then at a twisted evaluation by subtracting a singleton
from the simple sum.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 3000000
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Endoscopy.Classification Langlands.Endoscopy.GlobalPacket.Exhaustion

namespace Langlands.Stabilization.Global
universe k v w b
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X E C n} {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
    (D : Set Idx) (A : X.U.ClassParts X.D)

private def term (Y : J.system.Fam) (e : Idx) : ℂ :=
  B.iota e * B.contribution Φ id C' ψ e (B.representatives J.datum J.ell J.σ Y e)

private theorem term_eq_zero_of_notMem_support (Y : J.system.Fam) (e : Idx)
    (h : e ∉ B.support J.datum J.ell J.σ Y) : term J ψ Y e = 0 := by
  have hy : Y.val e = 0 := by_contra fun hn => h (Y.property.1.mem_toFinset.mpr hn)
  have hz : B.representatives J.datum J.ell J.σ Y e = 0 :=
    Subtype.ext (congrArg (fun x : J.system.Test e => x.val) hy)
  rw [term, hz, map_zero, mul_zero]

private theorem remaining_iff (hD : D ⊆ J.simple)
    (hf : B.FamilyIdentity J.datum J.ell J.σ id A (C' (Φ.t ψ))) :
    RemainingForms J ψ D A ↔
      ∀ Y : J.system.Fam,
        HasSum (fun j : J.simple => if j.val ∈ D then term J ψ Y j.val else 0) 0 := by
  have split (Y : J.system.Fam) (f : X.D.space) (hm : J.system.Matches f Y.val) :
      HasSum (fun j : J.simple => if j.val ∈ D then term J ψ Y j.val else 0)
        (Finsupp.mapDomain id (A f) (Φ.c ψ) -
          ∑ e ∈ B.support J.datum J.ell J.σ Y, if e ∈ D then 0 else term J ψ Y e) := by
    let g := fun e => if e ∈ D then term J ψ Y e else 0
    have hg : Function.support g ⊆ J.simple := by
      intro e he
      exact hD (by_contra fun hn => he (ite_eq_right hn))
    apply (hasSum_subtype_iff_of_support_subset hg).mpr
    have hc := DFunLike.congr_fun (hf f Y hm) (Φ.c ψ)
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    change Finsupp.mapDomain id (A f) (Φ.c ψ) =
      ∑ e ∈ B.support J.datum J.ell J.σ Y, term J ψ Y e at hc
    rw [hc, ← Finset.sum_sub_distrib]
    have h : HasSum g (∑ e ∈ B.support J.datum J.ell J.σ Y, g e) := by
      apply hasSum_sum_of_ne_finset_zero
      intro e he
      simp [g, term_eq_zero_of_notMem_support J ψ Y e he]
    convert h using 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ D <;> simp [g, he]
  constructor
  · intro hr Y
    obtain ⟨f, hm, h⟩ := hr Y
    have hs := split Y f hm
    change Finsupp.mapDomain id (A f) (Φ.c ψ) =
      ∑ e ∈ B.support J.datum J.ell J.σ Y, if e ∈ D then 0 else term J ψ Y e at h
    rw [h, sub_self] at hs
    exact hs
  · intro hs Y
    obtain ⟨f, hm⟩ := Y.property.2
    exact ⟨f, hm, sub_eq_zero.mp ((split Y f hm).unique (hs Y))⟩

/-- The omitted sum tests the shorter family identity. A matching twisted
evaluation computes this sum without assuming agreement at the chosen datum. -/
theorem heckeSimpleSum : HeckeSimpleSumStatement.{k,v,w,b} := by
  intro F _ _ E _ _ _ C n X Φ Idx W _ _ L a B C' J ψ D U hD hf y V omitted shorter
  have criterion : shorter ↔ ∀ Y, HasSum (omitted Y) 0 := remaining_iff J ψ D _ hD hf
  refine ⟨criterion, ?_, ?_⟩
  · intro T η hη h
    apply criterion.mpr
    intro Y
    refine hasSum_zero.congr_fun fun j => ?_
    by_cases hj : j.val ∈ D
    · have hz := (((heckeDeterminant J ψ).1 T η hη).1 j (h j hj)).stable
      simp [omitted, hj, V, hz]
    · simp [omitted, hj]
  intro iso R hR hs hi he hc i hother eval main
  have total (Y : J.system.Fam) (f : X.D.space) (p : Idx → ℂ) (h : eval Y f p) :
      HasSum (omitted Y) (B.iota i.val * (p i.val - main Y)) := by
    have hfull : HasSum (fun j : J.simple => B.iota j.val * V Y j) (B.iota i.val * p i.val) :=
      (iso Φ R ψ hR hs hi he B U C' J i f (y Y) p hc h.1 h.2).1
    have hkeep : HasSum (fun j : J.simple => if j.val ∈ D then 0 else B.iota j.val * V Y j)
        (B.iota i.val * main Y) := by
      refine (hasSum_ite_eq i _).congr_fun fun j => ?_
      by_cases hj : j = i
      · subst j
        by_cases hd : i.val ∈ D <;> simp [hd, main]
      by_cases hd : j.val ∈ D
      · simp [hj, hd]
      · simp [hj, hd, hother j hd hj Y]
    rw [mul_sub]
    refine (hfull.sub hkeep).congr_fun fun j => ?_
    by_cases hj : j.val ∈ D <;> simp [omitted, hj]
  have sufficient (h : ∀ Y, ∃ f p, eval Y f p ∧ p i.val = main Y) : shorter := by
    apply criterion.mpr
    intro Y
    obtain ⟨f, p, ev, hp⟩ := h Y
    have ht := total Y f p ev
    rw [hp, sub_self, mul_zero] at ht
    exact ht
  refine ⟨total, sufficient, fun cover => ⟨?_, ?_⟩⟩
  · intro hr Y f p ev
    have hw : B.iota i.val ≠ 0 := by
      rw [J.coefficient i]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (J.positive i))
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((total Y f p ev).unique (criterion.mp hr Y))).resolve_left hw)
  · intro h
    apply sufficient
    intro Y
    obtain ⟨f, p, ev⟩ := cover Y
    exact ⟨f, p, ev, h Y f p ev⟩

end Langlands.Stabilization.Global
