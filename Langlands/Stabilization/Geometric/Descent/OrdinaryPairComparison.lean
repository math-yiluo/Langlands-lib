import Langlands.Stabilization.Geometric.Descent.PureOrbitRatios

/-! # The ordinary coefficient formula with independently chosen descendant measures -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantTerm

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    (X : InvariantTerm.{u,v,w,r} A e) {K : ∀ i, Levels (G.component i).G}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {hK : HyperspecialOutside S (K X.i)} {hs : BoundedOutside S X.s}
    {f : RawInvariant χ S} {a : RawInvariant X.character S}

/-- Input of the ordinary coefficient descent at this semisimple element.
Use a pure representative in the full local class of the factor, with
ordinary orbital integrals agreeing on tests matched by regular germs. -/
def OrdinaryDescent (K : ∀ i, Levels (G.component i).G)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S (K X.i)) (hs : BoundedOutside S X.s)
    (f : RawInvariant χ S) (a : RawInvariant X.character S) : Prop :=
  ∀ (p : RationalPair G X.i X.s) (hm : p.Meets S (K X.i)),
    let x := X.pairOrbit p hS hK hs hm
    A.admissibleΓ (A.orbital x.orbitalClass) →
    ∃ (y : RationalOrbit X.character S) (m : OrbitalLift.QuotientMeasure x.heightPoint)
      (n : OrbitalLift.QuotientMeasure y.heightPoint) (c r : ℂˣ),
      y.s = 1 ∧ y.unipotentFactorClass = ⟨X.l, ConjClasses.mk
        (X.H.rationalAt S X.l (X.E.factor p))⟩ ∧
      x.HasOrbitalRatio A m c ∧ y.HasOrbitalRatio X.D n r ∧ X.R.MatchesMeasure m n 1 ∧
      f x m = invariantWeight (G.component X.i).reductive S (K X.i) X.s *
        (Nat.card (p.stabilizer S) : ℂ)⁻¹ * a y n

variable {X} {L : ∀ i, Levels (X.H.component i).G}
    (ha : UnipotentSeries.RawSource X.C L a) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hf : ∀ v, (X.H.rationalUnipotentLabels {v}).Finite) (hi : X.C.EllipticInputs)

include ha hp hf hi in
/-- A change of descendant representative and orbital measure alters the scale
of the matching integrals and the raw coefficient by inverse factors. -/
theorem rematch {x : RationalOrbit χ S} {y b : RationalOrbit X.character S}
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {n : OrbitalLift.QuotientMeasure y.heightPoint}
    {t : OrbitalLift.QuotientMeasure b.heightPoint} {r s : ℂˣ}
    (hb : X.D.orbital b.orbitalClass ∈ X.D.Γunip)
    (he : X.D.orbital y.orbitalClass = X.D.orbital b.orbitalClass)
    (hn : y.HasOrbitalRatio X.D n r) (ht : b.HasOrbitalRatio X.D t s)
    (hm : X.R.MatchesMeasure m n 1) :
    X.R.MatchesMeasure m t (r / s) ∧ a y n = a b t / ((r / s : ℂˣ) : ℂ) := by
  have h := ha.product_eq hp hf hi hb he ht hn
  constructor
  · intro u v huv
    rw [hm u v huv, hn.value_eq, ht.value_eq, he, Units.val_one, one_mul, Units.val_div_eq_div_val]
    have := s.ne_zero
    field_simp
  · rw [Units.val_div_eq_div_val, div_div_eq_mul_div]
    exact (eq_div_iff r.ne_zero).mpr h.symm

include ha hp hf hi in
/-- Specialize the original formula to the indexed Jordan products. -/
theorem OrdinaryDescent.comparison (h : X.OrdinaryDescent K hS hK hs f a)
    (hc : RationalComponentRatioStatement.{u}) (hcl : UnipotentClassStatement.{u})
    (hadm : A.admissibleΓ e) {hb : UnipotentBoundedStatement.{u}}
    (M : UnipotentIndices.Ratios X.D X.l hb hS) : X.RawComparison K hc hK hs M f a := by
  intro b hmeets
  have had : A.admissibleΓ (A.orbital (X.pairOrbit (X.pairAt hc b) hS hK hs hmeets).orbitalClass) := by
    rw [DistributionBasis.admissibleΓ, X.pairOrbit_semisimple]
    exact hadm
  obtain ⟨y, m, n, c, r, hs', hy, hm, hn, hm', he⟩ := h _ hmeets had
  have hu : X.D.orbital y.orbitalClass ∈ X.D.ΓunipAt (X.H.indices S y.i) := by
    change (X.D.semisimple _).val = X.Z.orbit (X.Z.domain S) _ 1
    rw [RationalOrbit.semisimple_orbital]
    change X.Z.orbit (X.Z.domain S) _ (X.H.rationalAt S y.i y.s) = _
    rw [hs', map_one]
  have he' : X.E.factor (X.pairAt hc b) = UnipotentIndices.rep b :=
    (X.E.factor_eq_iff _ _).mpr rfl
  have hu' := X.D.ΓunipAt_subset _ hu
  have hlabel : X.D.orbital y.orbitalClass = X.D.orbital (M.lifts.rep b).orbitalClass := by
    apply ((hcl X.D L ha.good y hu').2.2.2.2.2.2.1 _ (M.lifts.unip b)).mpr
    rw [hy, he']
    change _ = (⟨X.l, ConjClasses.mk (X.H.rationalAt S X.l (1⁻¹ * UnipotentIndices.rep b))⟩ :
      Σ i, ConjClasses (X.H.ComponentPoints S (X.H.indices S i)))
    rw [inv_one, one_mul]
  obtain ⟨hz, ha'⟩ := rematch ha hp hf hi (M.lifts.unip b) hlabel hn (M.realizes b) hm'
  refine ⟨m, c, r / M.ratio b, hm, hz, ?_⟩
  rw [he, ha']
  rfl

end Langlands.Stabilization.Geometric.Descent.InvariantTerm
