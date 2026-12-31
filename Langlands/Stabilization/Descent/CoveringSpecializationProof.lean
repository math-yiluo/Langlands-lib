import Langlands.Stabilization.Descent.CoveringSpecialization
import Langlands.Stabilization.Descent.ExceptionalParametersProof
import Langlands.Stabilization.Descent.ParameterLocalizationProof

/-! # Stable pullback and change of measure in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients DescentIdentity DescentIndividual StableParameters
open scoped Classical CategoryTheory.MonObj Nonstandard.Local

universe u v w

namespace CoveringSpecialization

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The marked coordinate is fixed locally, and the full centralizer Weyl
group absorbs the difference between global cocycles. -/
private theorem identity_fibre {A : Input F V} (D : A.Parameters) (m : Mark D) (O : A.Class)
    (h : AtIdentity D m O) : D.fibre O = {m.p.classOf} := by
  obtain ⟨he, v, hv⟩ := h
  let g := D.restriction v
  have hf : ∀ w, (D.target v).act w (g.torus m.p.mu) = g.torus m.p.mu := by
    intro w
    obtain ⟨u, rfl⟩ := (D.isRestriction v).1 w
    exact (g.weylAct u _).trans (congrArg g.torus (m.fixed u))
  have hfull : D.source.central m.p.mu = ⊤ := by
    rw [← m.torus, D.source.generated]
    simpa [m.ordinary] using m.generate
  ext z
  constructor
  · refine Quot.inductionOn z ?_
    intro p hp
    have hz : D.loc p.classOf = D.chiV O := hp
    have hl : (g.onPair p).classOf = (g.onPair m.p).classOf := congrFun (hz.trans he.symm) v
    apply p.same_class_at_centre m.p hfull
    exact hv ((g.onPair p).mu_of_class_eq (g.onPair m.p) hf hl)
  · rintro (rfl : z = m.p.classOf)
    exact he

variable {P : DescentPlaces F} {R : Finset P.D.Y} {Y : DescentAssembly.Family.{w,u} P V R}
  {h : Y.H} {M : Nonstandard.Presentations.{u}} {r : M.Row V}
  {B : Product Y h r} (C : Model.{u,v,w} B)

private theorem volume_ne_zero (r : M.Row V) : volume r ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  let dg := (r.model.D.dg a).val
  let _ : dg.IsHaarMeasure := (r.model.D.dg a).property
  have hp : 0 < dg (r.model.C.reference a) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos dg (r.model.C.interior a))
      (MeasureTheory.measure_mono interior_subset)
  have hf : dg (r.model.C.reference a) < ⊤ := (r.model.C.compact a).measure_lt_top
  exact_mod_cast (ENNReal.toReal_pos hp.ne' hf.ne).ne'

private theorem upstairs_stable : (C.up.node 1).stable = r.model.U.unipotent := by
  have ht := ((System.Parameters.parameterLocalization F V _ C.params C.rational
    C.endoscopic).2.2.1 r.model.U.index r.model.U.identityClass).2
  rw [identity_fibre _ _ _ C.identity, finsum_mem_singleton] at ht
  exact ht

private theorem downstairs_stable (f : (Y.o h).group.stable.Q) :
    (C.down.node (Y.o h).τ).stable ((Y.o h).group.lift.val f) = (Y.o h).unipotent f := by
  have hm := C.down.source.parameter
  rw [C.point] at hm
  change (Y.o h).params.SA (Y.o h).index C.down.source.p.classOf _ = _
  rw [← hm]
  rfl

private theorem chart_on_quotient (hd : (B.D.comp r.model.U.input.stable.classOf).comp
    r.model.U.input.ordinary.classOf = r.model.C.value r.model.D.dg)
    (t : r.model.U.input.ordinary.Q) :
    B.D (r.model.U.input.stable.classOf t) = volume r * r.model.U.unipotent t := by
  obtain ⟨φ, rfl⟩ := r.model.U.input.ordinary.kernel.mkQ_surjective t
  exact DFunLike.congr_fun hd φ

/-- The measure factor from projection also occurs in the chart value. -/
private theorem pull_lift (hd : (B.D.comp r.model.U.input.stable.classOf).comp
    r.model.U.input.ordinary.classOf = r.model.C.value r.model.D.dg)
    (f : (Y.o h).group.stable.Q) :
    (C.up.node 1).stable (C.pull ((Y.o h).group.lift.val f)) = B.D (B.pull f) := by
  have he := chart_on_quotient hd (C.pull ((Y.o h).group.lift.val f))
  have hl : (Y.o h).group.stable.classOf ((Y.o h).group.lift.val f) = f :=
    DFunLike.congr_fun (Y.o h).group.lift.property f
  erw [C.projects, hl, map_smul, smul_eq_mul] at he
  erw [upstairs_stable C]
  exact (mul_left_cancel₀ (volume_ne_zero r) he).symm

end CoveringSpecialization

open CoveringSpecialization

/-- The two measure factors cancel on lifting a stable test. -/
theorem coveringSpecialization : CoveringSpecializationStatement.{u,v,w} := by
  refine ⟨@CoveringSpecialization.identity_fibre, ?_⟩
  intro hs hi he hk hr hu hl ht F _ _ V P R Y h M r B C hd
  refine ⟨volume_ne_zero r, upstairs_stable C, ?_⟩
  have hc := (hs hi he hk hr hu hl ht C.family C.levels C.index).1
  rw [C.realizes] at hc
  apply LinearMap.ext
  intro f
  have hf := DFunLike.congr_fun hc ((Y.o h).group.lift.val f)
  change (↑(Y.o h).τ : ℂ)⁻¹ * (C.down.node (Y.o h).τ).stable ((Y.o h).group.lift.val f) =
    (↑(1 : ℝ) : ℂ)⁻¹ * (C.up.node 1).stable (C.pull ((Y.o h).group.lift.val f)) at hf
  erw [downstairs_stable C, pull_lift C hd, Complex.ofReal_one, inv_one, one_mul] at hf
  exact hf.symm

end Langlands.Stabilization.Descent
