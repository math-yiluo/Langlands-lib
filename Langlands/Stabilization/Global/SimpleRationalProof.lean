import Langlands.Stabilization.Global.SimpleRational
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.ChartNorm
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Lifting rational conjugacies to common regular points -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type v} [Group G]

private theorem pull_regular {Y : StableSpace F} (B : Symmetries Y)
    (ρ : rationalPoints Y.H →* G) (faithful : Function.Injective ρ)
    (ordinary : ∀ x, rationalPoints.map Y.θ.hom x = x)
    (top : Y.RegularProjection) (covers : B.Covers ρ)
    (x : rationalPoints Y.J) (q : Regular Y.φ)
    (h : IsConj (ρ (Y.E.project x)) (ρ (Y.E.project q.val))) :
    ∃ hx : Nonempty (RegularModel Y.φ x), B.Relates ⟨x,hx⟩ q 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨d, ⟨a, ha⟩, c, hc, hw, hd⟩ := covers g
  have eq : c.I.map (Y.E.project x) = (rationalTwist Y.θ).conj a (Y.E.project q.val) := by
    apply faithful
    change _ = ρ (a⁻¹ * Y.E.project q.val * rationalPoints.map Y.θ.hom a)
    rw [ordinary, hd, map_mul, map_mul, map_inv, ha, ← hg]
    group
  obtain ⟨b, hb⟩ := Y.S.action.surjective a
  let r : Regular Y.φ := ⟨(rationalTwist Y.φ).conj b q.val,
    q.property.elim fun m => ⟨m.transport (Y.J.innerIso b) (adjointAt_conj _ _ _)⟩⟩
  have er : c.I.map (Y.E.project x) = Y.E.project r.val := by
    change _ = Y.E.project ((rationalTwist Y.φ).conj b q.val)
    rw [Y.E.project_conj, hb, eq]
  have reg := (c.I.regular_iff (Y.E.project x)).mpr (er.symm ▸ (top r.val).mp r.property)
  let p : Regular Y.φ := ⟨x, (top x).mpr reg⟩
  have paired : c.I.paired Y.E Y.E p r := ⟨er, reg⟩
  refine ⟨p.property, c, hc, r, 1, paired, ?_, ?_⟩
  · rw [map_one, one_mul]
    have hq : geometricConjugate Y.φ q.val q.val := ⟨1, twistedSpace_conj_one _ _⟩
    exact (geometricConjugate_conj hq b).symm
  · rw [hw p r paired, map_one, inv_one, Units.val_one, one_mul]

private theorem pull_lower {V : StableSpace F} (lower : V.RegularProjection)
    (c : Symmetry V) (q : Regular V.φ) : ∃ p : Regular V.φ, c.I.paired V.E V.E p q := by
  obtain ⟨y, hy⟩ := c.I.mapEquiv.surjective (V.E.project q.val)
  obtain ⟨x, hx⟩ := V.S.action.surjective y
  have e : c.I.map (V.E.project x) = V.E.project q.val := by rw [hx]; exact hy
  have reg := (c.I.regular_iff (V.E.project x)).mpr (e.symm ▸ (lower q.val).mp q.property)
  exact ⟨⟨x, (lower x).mpr reg⟩, e, reg⟩

/-- Lift the base conjugacies and lower pair actions through the auxiliary projections. -/
theorem simpleRational : SimpleRationalStatement.{u,v,w} := by
  intro F _ _ _ _ G _
  constructor
  · intro Y B ρ one cases g
    by_cases hg : g ∈ ρ.range
    · exact ⟨1, by simpa using hg, one⟩
    rcases cases with surj | ⟨ε, hε, other⟩
    · exact (hg (surj g)).elim
    exact ⟨ε, other g hg, hε⟩
  intro Z e ρ H
  have lift := pull_regular (Z.sym (Z.top e)) ρ H.faithful H.ordinary H.top H.covers
  refine ⟨fun s => (H.relevant.false s).elim, ?_, ?_⟩
  · intro s t h q
    let W := Z.atPair e s (Z.pair e t) h
    let W' := Z.targetLevi e t
    obtain ⟨hp, rel⟩ := lift (W'.W.up.chart.j q.val.val) (W.W.up.ambient q) (by
      change IsConj (ρ ((Z.upper e).E.project (W'.W.up.chart.j q.val.val)))
        (ρ ((Z.upper e).E.project (W.W.up.chart.j q.val.val)))
      rw [W'.W.project, W.W.project]
      exact H.repeated s t h _)
    refine ⟨⟨q.val, hp⟩, 1, ?_, ?_⟩
    · rw [map_one, one_mul]
      exact ⟨1, twistedSpace_conj_one _ _⟩
    · rw [map_one, inv_one, Units.val_one]
      exact rel
  · intro s c hc q
    let W := Z.targetLevi e s
    obtain ⟨p, hp⟩ := pull_lower (H.lower s) c q.val
    obtain ⟨hw, act⟩ := H.action s c hc
    obtain ⟨hr, rel⟩ := lift (W.W.up.chart.j p.val) (W.W.up.ambient q) (by
      change IsConj (ρ ((Z.upper e).E.project (W.W.up.chart.j p.val)))
        (ρ ((Z.upper e).E.project (W.W.up.chart.j q.val.val)))
      rw [W.W.project, W.W.project, ← hp.1]
      exact act _)
    refine ⟨⟨p, hr⟩, hp, ?_⟩
    rw [hw p q.val hp, Units.val_one]
    exact rel

end Langlands.Stabilization.Global
