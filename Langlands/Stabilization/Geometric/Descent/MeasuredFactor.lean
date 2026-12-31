import Langlands.Stabilization.Geometric.Descent.MeasuredSystemSelection

/-! # The unipotent factor of a measured rational pair -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    (X : MeasuredOrbit.{u,v,w,r} p) {f : RawInvariant χ S}
    {g : RawInvariant (X.E.character χ) S} {b : RationalPair G p.i p.s}

/-- Take the raw coefficient on the descendant at the unipotent factor of `b`,
convert its measure to the descendant basis, and transport the line to `e`. -/
def FactorAt (g : RawInvariant (X.E.character χ) S) (b : RationalPair G p.i p.s)
    (e : A.Γ) (x : ℂ) : Prop :=
  ∃ (y : RationalOrbit (X.E.character χ) S) (n : OrbitalLift.QuotientMeasure y.heightPoint)
    (r : ℂˣ) (u : ↥(X.D.ΓunipAt (X.H.indices S X.l))),
    y.s = 1 ∧ y.unipotentFactorClass = ⟨X.l, ConjClasses.mk
      (X.H.rationalAt S X.l (X.E.factor b))⟩ ∧
    y.HasOrbitalRatio X.D n r ∧ X.D.orbital y.orbitalClass = u.val ∧
    x = X.R.lineScalar (A.invariant e) u * (g y n * (r : ℂ))

variable {X}

theorem FactorAt.unique {x x' : ℂ} (hx : X.FactorAt g b e x) (hx' : X.FactorAt g b e x')
    {L : ∀ i, Levels (X.H.component i).G} (ha : UnipotentSeries.RawSource X.C L g)
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (X.H.rationalUnipotentLabels {v}).Finite) (hi : X.C.EllipticInputs) : x = x' := by
  obtain ⟨y, n, r, u, _, hy, hn, hu, rfl⟩ := hx
  obtain ⟨z, m, s, v, _, hz, hm, hv, rfl⟩ := hx'
  have yu := X.D.ΓunipAt_subset _ (hu.symm ▸ u.property)
  have zu := X.D.ΓunipAt_subset _ (hv.symm ▸ v.property)
  have he : X.D.orbital z.orbitalClass = X.D.orbital y.orbitalClass :=
    ((unipotentClass X.D L ha.good z zu).2.2.2.2.2.2.1 _ yu).mpr (hz.trans hy.symm)
  have huv : u = v := Subtype.ext (hu.symm.trans (he.symm.trans hv))
  rw [huv, ha.product_eq hp hf hi yu he hn hm]

private theorem matching_scalar {x : RationalOrbit χ S} {y : RationalOrbit (X.E.character χ) S}
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {n : OrbitalLift.QuotientMeasure y.heightPoint}
    {c r z : ℂˣ} {u : ↥(X.D.ΓunipAt (X.H.indices S X.l))}
    (he : A.orbital x.orbitalClass = e) (hu : X.D.orbital y.orbitalClass = u.val)
    (hm : x.HasOrbitalRatio A m c) (hn : y.HasOrbitalRatio X.D n r)
    (hz : X.R.MatchesMeasure m n z) :
    X.R.lineScalar (A.invariant e) u = ((c / (z * r) : ℂˣ) : ℂ) := by
  have ht := (X.R.matchesMeasure_iff_smul hm hn hu z).mp hz
  rw [he] at ht
  have hs : X.R.ordinary u = ((c / (z * r) : ℂˣ) : ℂ) • A.invariant e := by
    rw [Units.val_div_eq_div_val, div_eq_inv_mul, mul_smul, ht, inv_smul_smul₀ (z * r).ne_zero]
  unfold JordanSlice.GermTransport.lineScalar
  split
  next h => exact smul_left_injective ℂ (A.invariant_ne_zero e) (h.choose_spec.symm.trans hs)
  next h => exact (h ⟨_, hs⟩).elim

/-- At any admissible ambient representative, measured pair descent produces
an actual descendant factor and a measured row realizing the source identity. -/
theorem PairDescent.factor (h : X.PairDescent f g) (hb : b.Meets S (K p.i))
    {x : RationalOrbit χ S} (hx : (⟨x.i, x.s, x.pair⟩ : RationalPairs G) = ⟨p.i, p.s, b⟩)
    (he : A.orbital x.orbitalClass = e) (hadm : A.admissibleΓ e) :
    ∃ (m : OrbitalLift.QuotientMeasure x.heightPoint) (c : ℂˣ) (v : ℂ),
      x.HasOrbitalRatio A m c ∧ X.FactorAt g b e v ∧
      f x m * (c : ℂ) = invariantWeight (G.component p.i).reductive S (K p.i) p.s *
        (Nat.card (b.stabilizer S) : ℂ)⁻¹ * v := by
  obtain ⟨y, m, n, c, r, z, hy, hy', hm, hn, hz, hv⟩ := h b hb x hx (he.symm ▸ hadm)
  have hi : y.i = X.l := congrArg Sigma.fst hy'
  have hu : X.D.orbital y.orbitalClass ∈ X.D.ΓunipAt (X.H.indices S X.l) := by
    rw [← congrArg (X.H.indices S) hi]
    change (X.D.semisimple _).val = X.E.center.orbit (X.E.center.domain S) _ 1
    rw [RationalOrbit.semisimple_orbital]
    change X.E.center.orbit (X.E.center.domain S) _ (X.H.rationalAt S y.i y.s) = _
    rw [hy, map_one]
  let u : ↥(X.D.ΓunipAt (X.H.indices S X.l)) := ⟨_, hu⟩
  refine ⟨m, c, _, hm, ⟨y, n, r, u, hy, hy', hn, rfl, rfl⟩, ?_⟩
  rw [hv, matching_scalar (X := X) (u := u) he rfl hm hn hz, Units.val_div_eq_div_val,
    Units.val_mul]
  have hr := r.ne_zero
  have hzz := z.ne_zero
  field_simp

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
