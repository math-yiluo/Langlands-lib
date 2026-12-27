import Langlands.Stabilization.Geometric.LocalSourceInduction

/-! # Weighted descent on the rows testing source cuspidality -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private StableLocalization.sum_row StableLocalization.same_sum from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- The two descent identities on regular arguments of the smaller Levi.
The two systems use identical splitting coefficients and constant terms. -/
structure OrdinaryDescent (laws : DescentLaws.{0}) (P : ComparisonDomain)
    (C : ComparisonInputs t L) where
  R : SourceSpace F
  A : Type
  [norm : NormedAddCommGroup A]
  [inner : InnerProductSpace ℝ A]
  [finite : FiniteDimensional ℝ A]
  J : Type
  [finiteJ : Fintype J]
  D : InducedDiagram t L R A J
  lower : ∀ j, ComparisonInputs (D.s j) (D.lower j)
  selected : ∀ j, D.d j ≠ 0 → P (lower j)
  ord : ∀ p : D.inner.L.regular,
    C.invariant.integral ((D.inner.constant laws).dualMap (R.tests.eval p.val)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap
        ((lower j).invariant.integral (R.tests.eval p.val))
  endo : ∀ p : D.inner.L.regular,
    C.E.integral C.stable ((D.inner.constant laws).dualMap (R.tests.eval p.val)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap
        ((lower j).E.integral (lower j).stable (R.tests.eval p.val))

/-- Stable descent on regular stable arguments of the smaller Levi, with
separate centre subgroups for the stable coefficients. -/
structure PrincipalDescent (laws : DescentLaws.{0}) (Q : StabilityDomain)
    (S : StableInputs t L) (B : LocalSystemB X) where
  R : SourceSpace F
  T : StableSource R
  A : Type
  [norm : NormedAddCommGroup A]
  [inner : InnerProductSpace ℝ A]
  [finite : FiniteDimensional ℝ A]
  J : Type
  [finiteJ : Fintype J]
  D : InducedDiagram t L R A J
  W : Type
  [group : Group W]
  ZG : Subgroup W
  ZM : Subgroup W
  ZL : J → Subgroup W
  lower : ∀ j, StableInputs (D.s j) (D.lower j)
  b : ∀ j, LocalSystemB (D.Y j)
  selected : ∀ j, D.e ZG ZM ZL j ≠ 0 → Q (lower j)
  desc : ∀ p : D.inner.L.regular,
    S.integral B ((D.inner.constant laws).dualMap (stableRow R.tests (sourceRows R T) p.val)) =
      ∑ j, (D.e ZG ZM ZL j : ℂ) • ((D.upper j).constant laws).dualMap
        ((lower j).integral (b j) (stableRow R.tests (sourceRows R T) p.val))

variable {laws : DescentLaws.{0}} {P : ComparisonDomain} {Q : StabilityDomain}
  {C : ComparisonInputs t L} {S : StableInputs t L} {B : LocalSystemB X}

abbrev OrdinaryDescent.levi (d : OrdinaryDescent laws P C) : SourceLevi M d.R :=
  letI := d.norm
  letI := d.inner
  d.D.inner

abbrev PrincipalDescent.levi (d : PrincipalDescent laws Q S B) : SourceLevi M d.R :=
  letI := d.norm
  letI := d.inner
  d.D.inner

theorem OrdinaryDescent.vanish (d : OrdinaryDescent laws P C)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (p : d.levi.L.regular) :
    weightedDefect C (M.tests.eval (d.levi.L.ambient p)) = 0 := by
  let := d.norm
  let := d.inner
  let := d.finite
  let := d.finiteJ
  have hi : (d.levi.constant laws).dualMap (d.R.tests.eval p.val) =
      M.tests.eval (d.levi.L.ambient p) := LinearMap.ext (d.levi.eval laws p)
  have hm := (sourceStabilityLaws d.R M).1 d.levi
  rw [← hi]
  exact d.D.induced_defect laws C ih d.lower d.selected _ (hm.1 (hm.2 p)) (d.ord p) (d.endo p)

omit [CharZero F] in
/-- Changing the stable source data on the same measured space does not
change any of its stable rows. -/
theorem stable_row_independent (S T : StableSource M) (p : Regular M.α) :
    stableRow M.tests (sourceRows M S) p = stableRow M.tests (sourceRows M T) p := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  erw [StableLocalization.sum_row, StableLocalization.sum_row, LinearMap.sum_apply,
    LinearMap.sum_apply]
  exact StableLocalization.same_sum S p (T.classes p) f

theorem PrincipalDescent.vanish (d : PrincipalDescent laws Q S B)
    (ih : LocalInductionHypotheses (StabilityAssertion Q) t L)
    (p : d.levi.L.regular) (f : X.tests.Q)
    (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) :
    S.integral B (stableRow M.tests (sourceRows M S.levi) (d.levi.L.ambient p)) f = 0 := by
  let := d.norm
  let := d.inner
  let := d.finite
  let := d.finiteJ
  let := d.group
  rw [← stable_induction d.levi laws S.levi d.T p]
  refine d.D.principal_vanishes laws d.ZG d.ZM d.ZL S B ih d.lower d.b d.selected _
    (fun j _ => ?_) (d.desc p) f hf
  rw [stable_row_independent d.T (d.lower j).levi]
  exact ((sourceStabilityLaws d.R d.R).2.1 (d.lower j).levi p.val).1

end Langlands.Stabilization.Geometric
