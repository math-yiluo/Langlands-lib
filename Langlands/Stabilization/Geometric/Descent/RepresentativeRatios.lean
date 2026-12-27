import Langlands.Stabilization.Geometric.Descent.LiftOrbitTransport
import Langlands.Stabilization.Geometric.Descent.OrbitalMeasureScale

/-! # Local unipotent normalization on a finite set of representatives -/

noncomputable section

open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {k : H.Indices S} {U : H.UnipotentRepresentatives S}

/-- The basis represents orbital integrals for one measure on each unipotent
point in the finite product of the given lists. -/
def RepresentativeRatios (D : DistributionBasis ζ S T) (k : H.Indices S)
    (U : H.UnipotentRepresentatives S) : Prop :=
  ∀ y : Z.domain S k, (∀ v : S, y.val v ∈ U.reps v (k v)) →
    (∀ v : S, ((H.localGroup v.val).component (k v)).Unipotent (y.val v)) →
    ∃ (c : ζ.OrbitalClass S) (m : OrbitalLift.QuotientMeasure y) (r : ℂˣ), D.OrbitalRatio c m r

namespace RepresentativeRatios

theorem rescale {y : Z.domain S k} {c : ζ.OrbitalClass S} {m : OrbitalLift.QuotientMeasure y}
    {r : ℂˣ} (hm : D.OrbitalRatio c m r) (n : OrbitalLift.QuotientMeasure y) :
    ∃ s : ℂˣ, D.OrbitalRatio c n s := by
  let t : ℂˣ := Units.mk0 (↑(orbitalScale n m) : ℂ) (by exact_mod_cast orbitalScale_ne_zero n m)
  refine ⟨t * r, hm.represents, ?_, ?_⟩
  · intro f
    rw [orbitalScale_spec n m]
    exact (hm.integrable f).smul_measure_nnreal
  · intro f
    have he : OrbitalLift.value n f = (↑(orbitalScale n m) : ℂ) * OrbitalLift.value m f := by
      rw [LocalDescendant.orbitalLift_value_eq, LocalDescendant.orbitalLift_value_eq,
        orbitalScale_spec n m, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rw [he, hm.value_eq, Units.val_mul, mul_assoc]
    rfl

variable (h : RepresentativeRatios D k U)

include h in
theorem atPoint (y : Z.domain S k)
    (hy : ∀ v : S, ((H.localGroup v.val).component (k v)).Unipotent (y.val v))
    (n : OrbitalLift.QuotientMeasure y) :
    ∃ (c : ζ.OrbitalClass S) (s : ℂˣ), D.OrbitalRatio c n s := by
  choose b hb hby using fun v => U.covers v (k v) (y.val v) (hy v)
  have hu (v : S) : ((H.localGroup v.val).component (k v)).Unipotent (b v) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (hby v).symm
    rw [← hg]
    exact (hy v).conj g
  let z : Z.domain S k := ⟨b, Z.unipotent_mem_domain T.arch k b hu⟩
  obtain ⟨c, m, r, hm⟩ := h z hb hu
  obtain ⟨g, hg⟩ := (Z.heightCorrection T.arch).conjugator k z.val y.val hby
  have he : Z.orbit (Z.domain S) k y.val = c.val := by
    apply Z.orbit_eq_of_point (x := ⟨k, y.val⟩)
    rw [← hm.represents]
    refine ⟨1, g, congrArg (Sigma.mk k) ?_⟩
    rw [map_one, one_mul, hg]
  have ey : y = twistedConj (MonoidHom.id _) g⁻¹ z := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact hg.symm
  subst y
  have hn : D.OrbitalRatio c (m.move g⁻¹) r :=
    ⟨he, fun f => (m.move_integrable g⁻¹ _).mpr (hm.integrable f),
      fun f => (m.move_eval g⁻¹ _).trans (hm.value_eq f)⟩
  exact ⟨c, rescale hn n⟩

include h in
theorem transportable {q : GlobalCentralExtension G Q} {j : G.Indices S}
    {x : Q.ComponentPoints S (q.indicesAt S j)} (d : LocalDescendant q x k)
    (a : UnipotentLift D k) : d.Transportable a := by
  intro l
  have hu (v : S) : ((H.localGroup v.val).component (k v)).Unipotent
      ((d.liftPoint l a).val v) := d.liftAut_unipotent l a.point.val v (a.unipotent v)
  obtain ⟨c, s, hs⟩ := h.atPoint (d.liftPoint l a) hu (d.liftMeasure l a)
  have hc : D.orbital c ∈ D.ΓunipAt k :=
    (D.orbitalPart c).unique ⟨k, d.liftPoint l a, 1, hs.represents.symm, rfl,
      fun v => (hu v).hasSemisimplePart_one⟩
  exact ⟨⟨d.liftPoint l a, hu, c, hc, d.liftMeasure l a, s, hs⟩,
    d.inclusion_liftAut l a.point.val, ⟨d.liftTransport l a⟩⟩

end RepresentativeRatios
end Langlands.Stabilization.Geometric.Descent
