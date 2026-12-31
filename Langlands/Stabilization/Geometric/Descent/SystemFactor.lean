import Langlands.Stabilization.Geometric.Descent.MeasuredFactor
import Langlands.Stabilization.Geometric.Descent.PairWeight
import Langlands.Stabilization.Geometric.Descent.FiniteSimultaneousClasses
import Langlands.Stabilization.Geometric.Descent.SingleProjection

/-! # Descendant factors for simultaneous classes in one coefficient system -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S)

/-- The bounded representatives and ordinary pair descent required in `SystemData`. -/
def SystemCover : Prop :=
  ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
    Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (X : MeasuredOrbit.{u,v,w,r} p),
      X.SystemInput B (B.a h)

/-- A presentation of a simultaneous class at a bounded lift with a measured descendant. -/
structure ClassLift (c : ↥(atLabel q e (B.K h))) where
  d : RationalFibre q (A.semisimple (A.orbital a))
  p : RationalFibre.BoundedRep (B.K h) d
  X : MeasuredOrbit.{u,v,w,r} p
  input : X.SystemInput B (B.a h)
  pair : RationalPair G p.i p.s
  meets : pair.Meets S (B.K h p.i)
  represents : ofPair q S (B.K h) ⟨p.i, p.s, pair⟩ = c.val

variable {B h a} {c : ↥(atLabel q e (B.K h))}

theorem SystemCover.lift (U : SystemCover B h a)
    (hs : A.semisimple e = A.semisimple (A.orbital a)) (hw : c.val.weight ≠ 0) :
    Nonempty (ClassLift B h a c) := by
  obtain ⟨x, he, hm, hx⟩ := c.property
  rw [← hx] at hw
  obtain ⟨hell, g, hg⟩ :=
    (invariantWeight_ne_zero_iff (G.component x.i).reductive S (B.K h x.i) x.s).mp hw
  let d : RationalFibre q (A.semisimple (A.orbital a)) :=
    ⟨(x.fibre q he).val, by rw [← hs]; exact (x.fibre q he).property⟩
  obtain ⟨p, X, J⟩ := U d ⟨⟨x.i, x.s, x.jordan.1, rfl, x.boundedSS.descent, hell, g, hg⟩⟩
  obtain ⟨b, hb, hsame⟩ := x.pair.normalize (q := q) (K := B.K h) p.semisimple T.arch
    ((B.source h).good _) x.boundedSS.descent p.bounded hm p.represents
  exact ⟨⟨d, p, X, J, b, hb, (ofPair_eq_iff.mpr hsame).symm.trans hx⟩⟩

namespace ClassLift

variable (L : ClassLift B h a c)

include L in
theorem weight_ne_zero : c.val.weight ≠ 0 := by
  rw [← L.represents]
  exact (invariantWeight_ne_zero_iff (G.component L.p.i).reductive S (B.K h L.p.i) L.p.s).mpr
    ⟨L.p.elliptic, L.p.g, L.p.conjugates⟩

include L in
theorem finite_fibre : {z ∈ atLabel q e (B.K h) | z.project = c.val.project}.Finite := by
  rw [← L.represents]
  exact SimultaneousClass.finite_fibre L.X.E L.p.semisimple L.p.bounded ((B.source h).good _)
    (UnipotentIndices.finite (L.input.finite.representatives S) L.X.l)

/-- The factor uses the descendant raw function supplied by the same system. -/
def Factor (v : ℂ) : Prop := L.X.FactorAt (B.a L.input.mem) L.pair e v

include L in
set_option maxHeartbeats 850000 in
theorem row (hadm : A.admissibleΓ e) :
    ∃ y : InvariantRow A, y.label = e ∧ y.rep.pair.Meets S (B.K h y.rep.i) ∧
      ofPair q S (B.K h) y.key = c.val ∧ ∃ v, L.Factor v ∧
        B.a h y.rep y.measure * (y.ratio : ℂ) =
          c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * v := by
  obtain ⟨_, _, _, _, hs, _, ⟨_, hw, I⟩, _⟩ := L.X.measured.normalize
  let Y := (L.X.block hs hw I).data.term
  let x := Y.pairOrbit L.pair T.arch ((B.source h).good _) L.p.bounded L.meets
  obtain ⟨t, he, _, ht⟩ := c.property
  have hsame := ofPair_eq_iff.mp (L.represents.trans ht.symm)
  have hx : A.orbital x.orbitalClass = e :=
    (congrArg A.orbital (hsame.orbitalClass_eq (a := x) (b := t))).trans he
  obtain ⟨m, z, v, hm, hv, hraw⟩ := L.input.descent.factor L.meets rfl hx hadm
  refine ⟨⟨x, m, z, hm, B.a h x m⟩, hx, L.meets, L.represents, v, hv, ?_⟩
  rw [← L.represents]
  exact hraw

variable (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) (hadm : A.admissibleΓ e)
    (hc : (B.a h).Compatible (q := q) e (B.K h))

include hp hadm hc

/-- Any factor computed on this lift works at every measured row of the class. -/
theorem factor_eq {v : ℂ} (hv : L.Factor v)
    (y : InvariantRow A) (he : y.label = e) (hm : y.rep.pair.Meets S (B.K h y.rep.i))
    (hy : ofPair q S (B.K h) y.key = c.val) :
    B.a h y.rep y.measure * (y.ratio : ℂ) =
      c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * v := by
  obtain ⟨z, _, hn, hz, v', hv', hraw⟩ := L.row hadm
  have heq : v' = v := FactorAt.unique hv' hv (B.source L.input.mem) hp
    (B.finite L.input.mem) (W.elliptic L.input.mem)
  exact (hc y z he hm hn (ofPair_eq_iff.mp (hy.trans hz.symm))).trans (heq ▸ hraw)

/-- Changing the lift or even the measured descendant preserves the factor. -/
theorem unique {a' : χ.OrbitalClass S} {M : ClassLift B h a' c} {v v' : ℂ}
    (hv : L.Factor v) (hv' : M.Factor v') : v = v' := by
  obtain ⟨y, he, hm, hy, _⟩ := L.row hadm
  apply mul_left_cancel₀ (mul_ne_zero L.weight_ne_zero (inv_ne_zero c.val.componentOrder_ne_zero))
  exact (L.factor_eq hp hadm hc hv y he hm hy).symm.trans (M.factor_eq hp hadm hc hv' y he hm hy)

end ClassLift

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
