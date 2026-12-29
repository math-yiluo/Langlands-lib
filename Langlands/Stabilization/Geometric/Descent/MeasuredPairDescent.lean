import Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

/-! # Raw Jordan products with a variable ratio of orbital measures -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block
attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S}

theorem InvariantTerm.rematch_scaled {e : A.Γ} {X : InvariantTerm.{u,v,w,r} A e}
    {L : ∀ i, Levels (X.H.component i).G} {g : RawInvariant X.character S}
    (ha : UnipotentSeries.RawSource X.C L g) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (X.H.rationalUnipotentLabels {v}).Finite) (hi : X.C.EllipticInputs)
    {x : RationalOrbit χ S} {y b : RationalOrbit X.character S}
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {n : OrbitalLift.QuotientMeasure y.heightPoint}
    {t : OrbitalLift.QuotientMeasure b.heightPoint} {r s z : ℂˣ}
    (hb : X.D.orbital b.orbitalClass ∈ X.D.Γunip)
    (he : X.D.orbital y.orbitalClass = X.D.orbital b.orbitalClass)
    (hn : y.HasOrbitalRatio X.D n r) (ht : b.HasOrbitalRatio X.D t s)
    (hm : X.R.MatchesMeasure m n z) :
    X.R.MatchesMeasure m t (z * (r / s)) ∧
      g y n / (z : ℂ) = g b t / ((z * (r / s) : ℂˣ) : ℂ) := by
  have h := ha.product_eq hp hf hi hb he ht hn
  constructor
  · intro u v huv
    rw [hm u v huv, hn.value_eq, ht.value_eq, he, Units.val_mul, Units.val_div_eq_div_val,
      mul_assoc, ← mul_assoc _ (s : ℂ), div_mul_cancel₀ _ s.ne_zero]
  · rw [Units.val_mul, Units.val_div_eq_div_val, mul_comm (z : ℂ), ← div_div, div_div_eq_mul_div]
    exact congrArg (· / (z : ℂ)) ((eq_div_iff r.ne_zero).mpr h.symm)

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)
    {g : RawInvariant (X.E.character χ) S}

/-- The ordinary formula for measured Jordan products over this lift, expressed in the
original coordinates. The two measures may be matched up to an arbitrary unit. -/
def PairDescent (f : RawInvariant χ S) (g : RawInvariant (X.E.character χ) S) : Prop :=
  ∀ (b : RationalPair G p.i p.s), b.Meets S (K p.i) → ∀ x : RationalOrbit χ S,
    (⟨x.i, x.s, x.pair⟩ : Σ i, Σ s, RationalPair G i s) = ⟨p.i, p.s, b⟩ →
    A.admissibleΓ (A.orbital x.orbitalClass) →
    ∃ (y : RationalOrbit (X.E.character χ) S) (m : OrbitalLift.QuotientMeasure x.heightPoint)
      (n : OrbitalLift.QuotientMeasure y.heightPoint) (c r z : ℂˣ),
      y.s = 1 ∧ y.unipotentFactorClass = ⟨X.l, ConjClasses.mk
        (X.H.rationalAt S X.l (X.E.factor b))⟩ ∧
      x.HasOrbitalRatio A m c ∧ y.HasOrbitalRatio X.D n r ∧ X.R.MatchesMeasure m n z ∧
      f x m = invariantWeight (G.component p.i).reductive S (K p.i) p.s *
        (Nat.card (b.stabilizer S) : ℂ)⁻¹ * (g y n / (z : ℂ))

variable {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))

theorem matchesMeasure {x : RationalOrbit χ S} {y : RationalOrbit (X.E.character χ) S}
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {n : OrbitalLift.QuotientMeasure y.heightPoint}
    {z : ℂˣ} (hm : X.R.MatchesMeasure m n z) :
    (X.block hs hw I).data.R.MatchesMeasure (p := x) (b := y) m n z := by
  intro u v huv
  apply hm u v
  rw [← (p.descendantSlice T.arch X.E).germ_eq_iff_integral .ordinary X.R.ambient X.R.descendant]
  have h := ((p.descendantSlice T.arch X.E).germ_eq_iff_integral .ordinary
    (X.block hs hw I).data.R.ambient (X.block hs hw I).data.R.descendant u v).mpr huv
  exact ((JordanSlice.rescale_ambient hw u).symm.trans
    ((JordanSlice.assemble_germ I.block.install u).symm.trans h)).trans
      (JordanSlice.rescale_descendant hs v)

set_option maxHeartbeats 850000 in
theorem comparison (h : X.PairDescent f g) {L : ∀ i, Levels (X.H.component i).G}
    (ha : UnipotentSeries.RawSource (X.C.rescale s) L g)
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (X.H.rationalUnipotentLabels {v}).Finite) (hi : X.C.EllipticInputs)
    (hadm : A.admissibleΓ (A.orbital a)) (hK : HyperspecialOutside S (K p.i))
    (M : UnipotentIndices.Ratios (X.D.rescale s) X.l unipotentBounded T.arch) :
    (X.block hs hw I).data.term.RawComparison K rationalComponentRatio hK p.bounded M f g := by
  let Y := (X.block hs hw I).data.term
  intro b hmeets
  change ↥(UnipotentIndices X.H S X.l) at b
  let t := Y.pairAt rationalComponentRatio b
  let x := Y.pairOrbit t T.arch hK p.bounded hmeets
  have had : A.admissibleΓ (A.orbital x.orbitalClass) := by
    have hh := Y.pairOrbit_semisimple t T.arch hK p.bounded hmeets
    rw [RationalOrbit.semisimple_orbital] at hh
    rw [DistributionBasis.admissibleΓ, RationalOrbit.semisimple_orbital]
    exact hh.symm ▸ hadm
  obtain ⟨y, m, n, c, r, z, hy, he, hm, hn, hz, hv⟩ := h t hmeets x rfl had
  have hu : X.D.orbital y.orbitalClass ∈ X.D.ΓunipAt (X.H.indices S y.i) := by
    change (X.D.semisimple _).val = X.E.center.orbit (X.E.center.domain S) _ 1
    rw [RationalOrbit.semisimple_orbital]
    change X.E.center.orbit (X.E.center.domain S) _ (X.H.rationalAt S y.i y.s) = _
    rw [hy, map_one]
  have ht : X.E.factor t = UnipotentIndices.rep b := (X.E.factor_eq_iff _ _).mpr rfl
  have hlabel : (X.D.rescale s).orbital y.orbitalClass =
      (X.D.rescale s).orbital (M.lifts.rep b).orbitalClass := by
    apply ((unipotentClass (X.D.rescale s) L ha.good y
      (X.D.ΓunipAt_subset _ hu)).2.2.2.2.2.2.1 _ (M.lifts.unip b)).mpr
    rw [he, ht]
    change _ = (⟨X.l, ConjClasses.mk (X.H.rationalAt S X.l (1⁻¹ * UnipotentIndices.rep b))⟩ :
      Σ i, ConjClasses (X.H.ComponentPoints S (X.H.indices S i)))
    rw [inv_one, one_mul]
  obtain ⟨hm', hv'⟩ := InvariantTerm.rematch_scaled (X := Y) ha hp hf
    ((X.C.rescale_inputs s).mpr hi) (M.lifts.unip b) hlabel (X.D.rescale_ratio s hn)
    (M.realizes b) (X.matchesMeasure hs hw I hz)
  refine ⟨m, c * (w (A.orbital x.orbitalClass))⁻¹, _, ?_, hm', ?_⟩
  · have hr := A.rescale_ratio w hm
    refine ⟨hr.represents, hr.integrable, fun u => ?_⟩
    rw [hr.value_eq, assemble_orbital I.block.install]
  · rw [hv, hv']
    rfl

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
