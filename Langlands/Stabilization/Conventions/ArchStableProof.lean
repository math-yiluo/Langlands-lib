import Langlands.Stabilization.Conventions.ArchStableStatement
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

/-! # Stable sums in paired smooth auxiliary charts -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Conventions
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem trivial_weight {G X : Type u} [Group G] (A : TwistedSpace G X) (p : X)
    (f : X → ℂ) (x : G) :
    weightedOrbit A p le_rfl 1 f (Quotient.mk _ x) = f (A.conj x p) := by
  have h : A.centralizer p ≤ (1 : G →* ℂˣ).ker := fun _ _ => rfl
  rw [weightedOrbit, dite_eq_left h, descend_mk]
  simp

set_option maxHeartbeats 800000 in
theorem archStable : ArchStableStatement.{u} := by
  intro F _ H J K V _ _ _ _ _ _ θ φ σ ψ E B S T I w W U _ _ _ _ _ _ e he hm ho hs
  have single (p : Regular φ) (q : Regular ψ) (a : I.map (E.project p.val) = B.project q.val)
      (f : auxiliaryTests S W) :
      Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv ψ) q.val (T.orbit q) 1 (e f).val =
      (w p.val q.val : ℂ) *
        Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv φ) p.val (S.orbit p) 1 f.val := by
    obtain ⟨Q, mp, hQ⟩ := hm p q a
    let g := weightedOrbit (rationalTwist ψ) q.val le_rfl 1 (e f).val
    let l := weightedOrbit (rationalTwist φ) p.val le_rfl 1 f.val
    have val (z : LeftQuotient ((rationalTwist φ).centralizer p.val)) :
        g (Q z) = (w p.val q.val : ℂ) * l z := by
      induction z using Quotient.inductionOn with
      | h x =>
        obtain ⟨y, b⟩ := B.project_surjective (rationalPoints.map I.group.hom (E.project x))
        have c : I.map (E.project ((rationalTwist φ).conj x p.val)) =
            B.project ((rationalTwist ψ).conj y q.val) := by
          rw [E.project_conj, B.project_conj, I.map_conj, b, a]
        unfold g l
        rw [hQ x y b.symm, trivial_weight, trivial_weight, he f _ _ c, ho _ _ a x y b.symm]
    refine (MeasurePreserving.integral_comp' (f := Q) mp g).symm.trans ?_
    change (∫ z, g (Q z) ∂(S.orbit p).ν) = _ * (∫ z, l z ∂(S.orbit p).ν)
    simp_rw [val]
    exact integral_const_mul _ _
  have pair (p q) (a : I.paired E B p q) (R : StableRepresentatives φ p) :
      ∃ L : StableRepresentatives ψ q, ∀ f,
        stableOrbitalIntegral T q L (e f) = (w p.val q.val : ℂ) * stableOrbitalIntegral S p R f := by
    obtain ⟨L, b, hb⟩ := transitionClass H J K V θ φ σ ψ E B I p q a.1 a.2 R
    refine ⟨L, fun f => ?_⟩
    unfold stableOrbitalIntegral
    rw [Finset.mul_sum, ← Finset.sum_attach L.reps, ← Finset.sum_attach R.reps]
    symm
    apply Finset.sum_equiv b (by simp)
    intro r _
    obtain ⟨eq, joint⟩ := hb r
    rw [single r.val (b r).val eq, hs _ _ _ _ a.1 eq joint]
  refine ⟨pair, ?_⟩
  intro R L independent d d' hS hT
  have compare (p q) (a : I.paired E B p q) (f : auxiliaryTests S W) :
      stableOrbitalIntegral T q (L q) (e f) =
        (w p.val q.val : ℂ) * stableOrbitalIntegral S p (R p) f := by
    obtain ⟨L', hL⟩ := pair p q a (R p)
    rw [← independent q L', hL]
  have ker (f : auxiliaryTests S W) : (∀ p, stableOrbitalIntegral S p (R p) f = 0) ↔
      (∀ q, stableOrbitalIntegral T q (L q) (e f) = 0) := by
    constructor
    · intro h q
      refine congrFun (Continuous.ext_on d' (hT (e f)) (continuous_const (y := (0 : ℂ))) ?_) q
      rintro z ⟨r, hz⟩
      exact (compare r z hz f).trans (by rw [h, mul_zero])
    · intro h p
      refine congrFun (Continuous.ext_on d (hS f) (continuous_const (y := (0 : ℂ))) ?_) p
      rintro r ⟨z, hz⟩
      exact (mul_eq_zero.mp ((compare r z hz f).symm.trans (h z))).resolve_left (Units.ne_zero _)
  refine ⟨ker, fun δ => ?_⟩
  constructor
  · intro h g hg
    apply h (e.symm g)
    exact (ker _).mpr (by rw [e.apply_symm_apply]; exact hg)
  · intro h f hf
    have h' : δ (e.symm (e f)) = 0 := h (e f) ((ker f).mp hf)
    rwa [e.symm_apply_apply] at h'

end Langlands.Stabilization.Conventions
