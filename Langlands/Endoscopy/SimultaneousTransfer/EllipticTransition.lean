import Langlands.Endoscopy.SimultaneousTransfer.StableEllipticKernel
import Langlands.Endoscopy.SimultaneousTransfer.NormDensity

/-! # Transport of stable cuspidality across auxiliary extensions -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]

section
variable {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {σ : H ≅ H}
  {x : rationalPoints G} {y : rationalPoints H}

theorem EllipticAt.of_iso (hy : EllipticAt σ y) (e : G ≅ H)
    (h : (adjointAt θ x).hom ≫ e.hom = e.hom ≫ (adjointAt σ y).hom) :
    EllipticAt θ x := by
  intro χ hχ
  have hc := hy (χ ≫ e.hom) (by
    rw [Category.assoc, ← h, ← Category.assoc, hχ])
  simpa using hc.comp_iso e.symm

theorem EllipticAt.of_conj (g : rationalPoints G)
    (h : EllipticAt θ ((rationalTwist θ).conj g x)) : EllipticAt θ x := by
  apply h.of_iso (G.innerIso g).symm
  apply (cancel_mono (G.innerIso g).hom).mp
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    adjointAt_conj, Iso.inv_hom_id_assoc]

end

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (Y V : StableSpace F)

namespace StableSpace

/-- An auxiliary transition with its downstairs chart identification and
the measure and multiplier compatibility used for descent. -/
structure Change where
  C : Transition Y.S V.S
  I : ChartIso Y.θ V.θ
  aligned : C.Aligned I

namespace Change
variable {Y V} [CharZero F] (A : Y.Change V) (d : DescentLaws.{u})

include d in
private theorem descends :
    ∃! b : Y.tests.Q ≃ₗ[ℂ] V.tests.Q,
      (∀ f, b (Y.tests.classOf f) = V.tests.classOf (A.C.tests f)) ∧
      ∀ p q, A.I.paired Y.E V.E p q → ∀ x,
        V.tests.eval q (b x) = (A.C.weight p.val q.val : ℂ) * Y.tests.eval p x :=
  A.aligned.descent Y.s V.s V.coherent d.covariance d.transition d.paired
    (d.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s)
    (d.locallyConstant _ _ _ _ _ _ V.coherent V.tori V.s)

def equiv : Y.tests.Q ≃ₗ[ℂ] V.tests.Q := (A.descends d).exists.choose

theorem onTests (f : Y.tests.Test) :
    A.equiv d (Y.tests.classOf f) = V.tests.classOf (A.C.tests f) :=
  (A.descends d).exists.choose_spec.1 f

theorem eval (p : Regular Y.φ) (q : Regular V.φ) (h : A.I.paired Y.E V.E p q)
    (x : Y.tests.Q) :
    V.tests.eval q (A.equiv d x) = (A.C.weight p.val q.val : ℂ) * Y.tests.eval p x :=
  (A.descends d).exists.choose_spec.2 p q h x

theorem paired_elliptic {p : Regular Y.φ} {q : Regular V.φ}
    (h : A.I.paired Y.E V.E p q) {x : Y.tests.Q}
    (hx : A.equiv d x ∈ V.elliptic) (ne : Y.tests.eval p x ≠ 0) :
    EllipticAt Y.θ (Y.E.project p.val) := by
  have hn : V.tests.eval q (A.equiv d x) ≠ 0 := by
    rw [A.eval d p q h]
    exact mul_ne_zero (Units.ne_zero _) ne
  have he := (V.mem_elliptic _).mp hx q hn
  rw [← h.1] at he
  exact he.of_iso A.I.group (A.I.adjointAt_comp _)

/-- Use density only in the ambient regular space. The Levi image
supplies a neighborhood up to conjugacy. -/
theorem restrict_zero {U : StableSpace F} (W : TargetLevi Y U) (hp : W.W.down.IsProper)
    {x : Y.tests.Q} (hx : A.equiv d x ∈ V.elliptic) : W.restrict d x = 0 := by
  apply StableRestriction.eq_of_eval W.W U.s U.coherent U.central d.stableSeparation
  intro r
  rw [W.eval, map_zero]
  by_contra hn
  let t := W.W.up.ambient r
  have loc : IsLocallyConstant (fun p : Regular Y.φ => Y.tests.eval p x) := by
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    exact d.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s f
  have near : ∀ᶠ p : Regular Y.φ in 𝓝 t, ∃ b : rationalPoints U.J,
      ∃ g, (rationalTwist Y.φ).conj g (W.W.up.chart.j b) = p.val := by
    have h := W.W.up.near_image Y.E.innerUp r isOpen_univ (Set.mem_univ _)
    filter_upwards [((continuous_subtype_val.tendsto t).eventually h)] with p hp'
    obtain ⟨b, _, hb⟩ := hp'
    exact ⟨b, hb⟩
  have dense : Dense {p | ∃ q, A.I.paired Y.E V.E p q} :=
    (d.paired _ _ _ _ _ _ _ _ Y.E V.E A.I).1.mono interior_subset
  obtain ⟨p, ⟨q, hq⟩, he, b, g, hg⟩ :=
    ((mem_closure_iff_frequently.mp (dense t)).and_eventually
      ((loc.eventually_eq t).and near)).exists
  have hel := A.paired_elliptic d hq hx (fun h0 => hn (he.symm.trans h0))
  rw [← hg, Y.E.project_conj, W.W.project] at hel
  exact W.W.down.not_elliptic hp _ (EllipticAt.of_conj _ hel)

theorem pullback_cuspidal {M : LocalFamily.{u,w} F} {e : M.Ell}
    (B : (M.upper e).Change V)
    (hr : ∀ r, (M.targetLevi e r).W.down.IsProper)
    (hi : ∀ r, (M.other e r).W.down.IsProper)
    {y : V.tests.Q} (hy : y ∈ V.elliptic) :
    (B.equiv d).symm y ∈ (M.diagram d).stableCuspidal e := by
  have h : B.equiv d ((B.equiv d).symm y) ∈ V.elliptic := by
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  exact ⟨(Submodule.mem_iInf _).mpr fun r => B.restrict_zero d (M.targetLevi e r) (hr r) h,
    (Submodule.mem_iInf _).mpr fun r => B.restrict_zero d (M.other e r) (hi r) h⟩

/-- Intertwining on test functions, allowing equality modulo the stable kernel. -/
def Respects (P : Symmetries Y) (Q : Symmetries V) : Prop :=
  ∀ a ∈ P.members, ∃ b ∈ Q.members, ∀ f,
    V.tests.classOf (A.C.tests (a.C.tests f)) = V.tests.classOf (b.C.tests (A.C.tests f))

theorem pullback_fixed {P : Symmetries Y} {Q : Symmetries V} (h : A.Respects P Q)
    {y : V.tests.Q} (hy : ∀ b ∈ Q.group d, b y = y) :
    ∀ a ∈ P.group d, a ((A.equiv d).symm y) = (A.equiv d).symm y := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, ht⟩ := h a ha
  have he (x : Y.tests.Q) : A.equiv d (a.action d x) = b.action d (A.equiv d x) := by
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    change A.equiv d (a.action d (Y.tests.classOf f)) = b.action d (A.equiv d (Y.tests.classOf f))
    rw [a.onTests, A.onTests, A.onTests, b.onTests, ht]
  apply (A.equiv d).injective
  rw [he, LinearEquiv.apply_symm_apply]
  exact hy _ ⟨b, hb, rfl⟩

end Change
end StableSpace

end Langlands.Endoscopy.SimultaneousTransfer
