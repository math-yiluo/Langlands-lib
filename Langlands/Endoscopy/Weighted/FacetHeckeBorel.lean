import Langlands.Endoscopy.Weighted.FacetAlcoveClosure
import Langlands.Endoscopy.Weighted.FacetPointIndex
import Langlands.Endoscopy.Weighted.FacetFixerStepBoundProof
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity
import Langlands.Endoscopy.Weighted.FacetHeckeFiltration
import Langlands.Endoscopy.Weighted.FacetIwahoriMotion
import Langlands.Endoscopy.Weighted.FacetGaloisBound

/-! # Recovering the pointwise alcove fixer from the residual filtrations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I S R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v v' p : ToralPoint D ℚ} {Z : Residual t v} {N : ℕ}

/-- For an interior point of a segment from an incident position, moving
its other endpoint within the open alcove preserves the alcove. -/
theorem Transport.InClosure.sameAlcove_interior {y z : ToralPoint D ℚ}
    (hc : t.InClosure v p) (hv : t.Position v) (hp : t.Position p)
    (hy : t.Position y) (hpy : t.SameAlcove p y) (hz : z ∈ openSegment ℚ v y) :
    t.SameAlcove p z := by
  rw [sameAlcove_iff hp (hv.segment hy (openSegment_subset_segment ℚ _ _ hz))]
  intro a c hH
  have hlevel (hi : (segment ℚ v p ∩ t.rootLevel a c).Nonempty) :
      v (D.datum.root a) = c := by
    obtain ⟨x, hx, hx'⟩ := hi
    exact (congrArg (fun z : ToralPoint D ℚ => z (D.datum.root a)) (hc _ hH x hx hx').symm).trans hx'.2
  rw [segment_inter_rootLevel_iff hv hp] at hlevel
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hz
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases (sameAlcove_iff hp hy).mp hpy a c hH with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hvc : v (D.datum.root a) ≤ c := le_of_not_gt fun hgt =>
      hgt.ne (hlevel (.inr ⟨h.le, hgt.le⟩)).symm
    exact .inl ⟨h, by nlinarith [mul_le_mul_of_nonneg_left hvc hr.le,
      mul_lt_mul_of_pos_left h' hs, congrArg (· * c) hrs]⟩
  · have hcv : c ≤ v (D.datum.root a) := le_of_not_gt fun hgt =>
      hgt.ne (hlevel (.inl ⟨hgt.le, h.le⟩))
    exact .inr ⟨h, by nlinarith [mul_le_mul_of_nonneg_left hcv hr.le,
      mul_lt_mul_of_pos_left h' hs, congrArg (· * c) hrs]⟩

private theorem first_step {m : ℕ} (hm : 0 < m) (v y : ToralPoint D ℚ) :
    NoCrossing R m v y ∨ ∃ z ∈ openSegment ℚ v y, NoCrossing R m v z := by
  refine NoCrossing.segment_induction R hm (fun a b => NoCrossing R m a b ∨
    ∃ z ∈ openSegment ℚ a b, NoCrossing R m a z) (fun _ _ h => .inl h) ?_ v y
  rintro a b c hb (h | ⟨z, hz, h⟩) -
  · exact .inr ⟨b, hb, h⟩
  · rw [openSegment_symm] at hb hz
    exact .inr ⟨z, by rw [openSegment_symm]; exact (Iwahori.split_openSegment hb hz).2, h⟩

private theorem allowed_iff_cut {y : ToralPoint D ℚ} {s d : ℚ} (z : t.grade v s) :
    z ∈ t.allowed y d v s ↔ z.val ∈ t.filtration v y s d := by
  simp only [Transport.allowed, Transport.filtration, Set.mem_ofPred_eq, z.property, true_and,
    rootDepth, LinearMap.sub_apply]
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  exact ⟨fun h ha => le_of_not_gt fun hlt => ha (h (by linarith)),
    fun h hlt => Classical.byContradiction fun hn => (show False by have := h hn; linarith)⟩

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {Y : Inherited t S W v₀ e P}

namespace Inherited.At

variable (U : Y.At Z)

/-- On the first grid step all rational lattice conditions can be tested
on individual grades at the starting position. -/
private theorem fixes_step (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) {y : ToralPoint D ℚ}
    (hy : t.Position y) (hpy : t.SameAlcove p y) {m : ℕ} (hm : 0 < m)
    (hgrid : Y.f.Gridded m) (hstep : NoCrossing R m v y)
    (g : U.compact.K) (hg : U.compact.red g ∈ t.borel Z p) : g.val ∈ Y.C.fixer y := by
  change Y.C.Fixes y g.val
  refine (FixesRational.fixesRational hN hD Y.words Y.realizes hy g.val).mpr
    ⟨U.valuationHeight_eq_zero g, fun d X => ?_⟩
  rw [Y.f.splitBound_iff, Y.f.splitBound_iff]
  obtain ⟨s, hs⟩ := hstep.exists_cut hm d
  obtain ⟨hle, hdet⟩ := hgrid.detect hs (U.compact.range_eq s).le
  by_cases hX : X ∈ Y.f.lattice v s
  · let x : Y.f.lattice v s := ⟨X, hX⟩
    have h := hdet ⟨_, U.compact.stable s g x⟩
    rw [U.compact.equivariant s g x, allowed_iff_cut, ← hg y hy hpy s d,
      ← allowed_iff_cut, ← hdet x] at h
    exact h
  · exact iff_of_false (fun h => hX (((U.gradedTranslation g).lattice s X).mp (hle h)))
      (fun h => hX (hle h))

/-- Inside the full point fixer the residual Borel is exactly the image
condition for fixing the incident alcove pointwise. -/
theorem red_mem_borel_iff (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (hv : t.Position v) (hp : t.Regular p) (hc : t.InClosure v p)
    (g : U.compact.K) : U.compact.red g ∈ t.borel Z p ↔ g.val ∈ Y.C.alcoveFixer t p := by
  refine ⟨fun hg => Chart.mem_alcoveFixer_iff.mpr fun y hy hpy => ?_, U.red_mem_borel g⟩
  obtain ⟨m, hm, -, -, hgrid⟩ := denominatorStatement Y.realizes Y.f
  rcases first_step (R := R) hm v y with h | ⟨z, hz, h⟩
  · exact U.fixes_step hN hD hy hpy hm hgrid h g hg
  have hz' := hv.segment hy (openSegment_subset_segment ℚ _ _ hz)
  have hpz := hc.sameAlcove_interior hv hp.1 hy hpy hz
  have hzy := hpz.symm.trans hpy hz' hp.1 hy
  have hbound := Y.realizes.fixer_relIndex_bound Iwahori.fixerStepBound hN hD Y.words Y.f
    hv hz' hy hz
  rw [AddSubgroup.relIndex_eq_one.mpr
    (Y.realizes.lattice_zero_le_of_sameAlcove Y.f hz' hy hzy)] at hbound
  have hn : (Y.C.fixer y).relIndex (Y.C.fixer z ⊓ Y.C.fixer v) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left)
      (Y.realizes.fixer_relIndex_ne_zero hN hD Y.words hz' hy)
  exact (Subgroup.relIndex_eq_one.mp (le_antisymm hbound (Nat.pos_of_ne_zero hn)))
    ⟨U.fixes_step hN hD hz' hpz hm hgrid h g hg, (U.full _).mp g.property⟩

variable (hrec : ∀ g : U.compact.K, U.compact.red g ∈ t.borel Z p → g.val ∈ Y.C.alcoveFixer t p)

include hrec in
/-- The grade kernel fixes every such incident alcove pointwise. -/
theorem gradeKernel_le_alcoveFixer : U.gradeKernel ≤ Y.C.alcoveFixer t p := by
  rintro _ ⟨g, hg, rfl⟩
  apply hrec g
  intro y hy hpy d s z
  change U.gradePerm g = 1 at hg
  change z.val ∈ t.filtration v y d s ↔ (U.gradePerm g d z).val ∈ t.filtration v y d s
  rw [hg]
  rfl

/-- If the translation and a lift transport the cuts by the same motion, their
quotient in the point fixer preserves every cut. Only equality of root values
is needed at the target position. -/
theorem red_mem_borel_of_sends (hv : t.Position v) {n : t.iwahoriWeyl v₀}
    {m g : rationalPoints Y.C.G} {τ : ∀ d, t.grade v d ≃+ t.grade v' d}
    (hm : Y.f.GradedTranslation v v' m τ) (hg : Y.C.Lifts t n g)
    (hr : ∀ a : R, n.val v (D.datum.root a) = v' (D.datum.root a))
    (he : valuationHeight Y.C.G g = valuationHeight Y.C.G m)
    (hs : t.Sends n (fun d z => τ d z)) :
    ∃ k : U.compact.K, m⁻¹ * g = k.val ∧ U.compact.red k ∈ t.borel Z p := by
  have hb : Y.C.CarriesBounds v v' g := fun d X =>
    ((Y.C.splitBound_eq_iff.mpr hr) d _).symm.trans ((hg v hv).bounds d X)
  let k : U.compact.K := ⟨m⁻¹ * g, (U.coset_iff hm.bounds g).mpr ⟨hb, he⟩⟩
  refine ⟨k, rfl, ?_⟩
  have hl : Y.C.Lifts t n (m * k.val) := by
    change Y.C.Lifts t n (m * (m⁻¹ * g))
    rwa [mul_inv_cancel_left]
  have hs' := (hm.mul (U.gradedTranslation k)).sends U.compact.range_eq hl
  intro y hy hpy d s z
  exact (hs' y hy d s z).trans (hs y hy d s (U.gradeMap k d z)).symm

include hrec in
/-- Absorb the discrepancy on the right of a lift into the incident alcove fixer. -/
theorem factor_of_sends (hv : t.Position v) {n : t.iwahoriWeyl v₀}
    {m g : rationalPoints Y.C.G} {τ : ∀ d, t.grade v d ≃+ t.grade v' d}
    (hm : Y.f.GradedTranslation v v' m τ) (hg : Y.C.Lifts t n g)
    (hr : ∀ a : R, n.val v (D.datum.root a) = v' (D.datum.root a))
    (he : valuationHeight Y.C.G g = valuationHeight Y.C.G m)
    (hs : t.Sends n (fun d z => τ d z)) :
    ∃ i ∈ Y.C.alcoveFixer t p, m = g * i := by
  obtain ⟨k, hk, hb⟩ := U.red_mem_borel_of_sends (p := p) hv hm hg hr he hs
  refine ⟨k.val⁻¹, (Y.C.alcoveFixer t p).inv_mem (hrec k hb), ?_⟩
  rw [← hk, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end Inherited.At
end Langlands.Endoscopy.Weighted.Facet
