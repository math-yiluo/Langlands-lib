import Langlands.Stabilization.Geometric.LocalSourceProjected
import Langlands.Stabilization.Geometric.LocalSupplementaryElliptic

/-! # Auxiliary height projection for tests of fixed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {e : LocalWeightedDatum M (WeilAt k)} {H : AuxiliaryHeight e.Y B}
  {L : SourceLevi X M} {Z : FullCentre e.Y} {G : SourceCentre X}
  {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)

/-- Height comparison with the source norm and compatibility of the
projected shifts with the specified central points. -/
structure AuxiliaryProjection (L : SourceLevi X M) (G : SourceCentre X)
    (e : LocalWeightedDatum M (WeilAt k)) (H : AuxiliaryHeight e.Y B) (Z : FullCentre e.Y) where
  source : SourceHeight M
  transfer : TransferParameters e source.param H.fibres
  project : B → HeightImage M.α
  norm_height : ∀ c, project (H.height c) = source.height (transfer.norm c)
  lift : Z.lifts → G.Z
  translate : ∀ (z : Z.lifts) b,
    leviHeight L.L (project (b + H.chart.linear (Additive.ofMul z.val))) =
      leviHeight L.L (project b) + (twistedHeight X.α).linear (Additive.ofMul (lift z).val)

namespace AuxiliaryProjection

variable (P : AuxiliaryProjection L G e H Z)

def ambient (b : B) := leviHeight L.L (P.project b)

/-- On matching regular elements the projected height is the ambient
height of the source Levi element. -/
theorem matching (r : e.pair.N.rows e.Y.E) (p : Regular M.α)
    (hp : p.val ∈ e.pair.N.locus e.Y.E r.val) :
    P.ambient (H.height (H.parameter.index r.val)) =
      (twistedHeight X.α).height (L.L.chart.j p.val) := by
  rw [ambient, P.norm_height, ← leviHeight_point]
  apply congrArg (leviHeight L.L)
  exact (congrArg P.source.height (P.transfer.matching r p hp).symm).trans
    (P.source.factors p).symm

/-- The input lies in the compact parabolic kernel at every height. -/
def input (b : B) : G.zeroTests T →ₗ[ℂ] T.zeroSpace LinearMap.id :=
  ((G.sliceClass (P.ambient b)).comp (G.zeroTests T).subtype).codRestrict _ fun f => by
    have hf := G.zero_slice T f (P.ambient b)
    rw [T.zeroSpace_comap] at hf
    exact Submodule.mem_comap.mp hf

theorem input_matching (r : e.pair.N.rows e.Y.E) (p : Regular M.α)
    (hp : p.val ∈ e.pair.N.locus e.Y.E r.val) (f : G.zeroTests T) :
    (P.input T (H.height (H.parameter.index r.val)) f).val = G.inputAt L p f.val :=
  congrArg (fun y => G.sliceClass y f.val) (P.matching r p hp)

theorem input_translate (z : Z.lifts) (p : Regular e.Y.φ) (f : G.zeroTests T) :
    CentralTranslation.invariantMap (G.measures (P.lift z))
        (P.input T (H.height (H.parameter.index (Z.shift z p))) f).val =
      (G.ζ (P.lift z) : ℂ)⁻¹ • (P.input T (H.height (H.parameter.index p)) f).val := by
  let b := H.height (H.parameter.index p)
  obtain ⟨x, hx⟩ := (twistedLog X.α).rangeRestrict_surjective (P.ambient b)
  have hy : (twistedHeight X.α).height x.toMul = P.ambient b := (zero_add _).trans hx
  have he : H.height (H.parameter.index (Z.shift z p)) =
      b + H.chart.linear (Additive.ofMul z.val) := by
    change H.height (H.fibres.Q.value (e.Y.E.project (z.val * p.val))) =
      H.height (H.fibres.Q.value (e.Y.E.project p.val)) + _
    rw [← H.factors, ← H.factors, height_mul_left]
  have h := G.slice_translate f.val (P.lift z) x.toMul
  rw [height_mul_left, hy, ambient, ← P.translate] at h
  rw [he]
  exact h

/-- Compact regular covariance, including the ratio of the two central
characters for the lift to the auxiliary group. -/
def Covariant (Ω : Set (Regular e.Y.φ)) (U : stableGeom e.Y →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ (z : Z.lifts) (p : Regular e.Y.φ), p ∈ Ω → ∀ x : X.tests.Q,
    SupplementaryDatum.regularValue (e := e) H U x (Z.shift z p) =
      (Z.ζ z : ℂ)⁻¹ * ((G.ζ (P.lift z) : ℂ) *
        SupplementaryDatum.regularValue (e := e) H U
          (CentralTranslation.invariantMap (G.measures (P.lift z)) x) p)

theorem regular_data {Ω : Set (Regular e.Y.φ)} {U : stableGeom e.Y →ₗ[ℂ] Dist X.tests}
    (shift : ∀ z p, p ∈ Ω → Z.shift z p ∈ Ω) (cov : P.Covariant Ω U)
    (f : G.zeroTests T) :
    Z.RegularData Ω (SupplementaryDatum.regularAt (e := e) H (P.input T) U f) := by
  refine ⟨shift, fun z p hp => ?_⟩
  unfold SupplementaryDatum.regularAt
  rw [cov z p hp, P.input_translate]
  unfold SupplementaryDatum.regularValue
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

end AuxiliaryProjection

namespace SupplementaryDatum

variable {F : Type} [Field F] [NumberField F] {E : Setting F}
  {d : E.Datum} {v : FinitePlace F} {t : LocalTriplet X}
  {P : ComparisonDomain} {laws : DescentLaws.{0}}

theorem nonelliptic_map (a : SupplementaryDatum d v e)
    [TotallyDisconnectedSpace (rationalPoints e.Y.J)]
    (π : AuxiliaryProjection L G e H Z)
    (N : NonellipticDescent laws P t L e)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I)
    {IE U : stableGeom e.Y →ₗ[ℂ] Dist X.tests} (eqs : N.Equations I IE U)
    {D : HeightChart (rationalPoints e.Y.J) R} (h : H.HeightComparison D)
    {K : Type*} {V : K → StableSpace k} (A : ∀ j, TargetLevi e.Y (V j)) :
    ¬ (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : G.zeroTests T →ₗ[ℂ] ↥(Z.orbital h ⊓ H.cuspidal laws A),
        a.RealizesAt (π.input T) U ε :=
  a.nonellipticAt N ih ord eqs (π.input T) Z h A

variable {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i))
  {H : AuxiliaryHeight (C.E.levi i).Y B}
  {D : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)]
  {Z : FullCentre (C.E.levi i).Y} (h : H.HeightComparison D)
  (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {K : Type*} (des : K → IndividualDescent laws P C i H.fibres)
  {V : StableSpace k} {A : TargetLevi V (C.E.levi i).Y}
  (N : MatchingLevi L (C.E.levi i) A)
  (m : StableCompactModification N.points (G.zeroTests T) H.orbital (fun p => H.eval p.val))
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

set_option maxHeartbeats 1000000 in
/-- The map for a locally elliptic supplementary datum, on the central
character test space with parabolic translated unipotent restrictions. -/
theorem elliptic_map {W : Set B} {Q : GermPairDomain}
    (D' : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D'.Matched (C.stable i)) (eqs : D'.Equations C.invariant.integral IE U)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (fin : ∀ c, FiniteDimensional ℂ (LocalTests (C.E.levi i).Y.tests
      (regularNear (C.E.levi i).Y.tests H.parameter.index {c})))
    (g : ∀ c, MatchingGermAt P Q C i (T.zeroSpace LinearMap.id) (H.centre fin c))
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts W)
    (row : ∀ f (p : N.points), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (adm : ∀ f, m.Admissible f) (bound : FullCentre.BoundedOver m W)
    (shift : ∀ z p, p ∈ N.points → Z.shift z p ∈ N.points)
    (cov : π.Covariant N.points U)
    (hat : ∀ f (z : Z.lifts) (p : N.points),
      m.Shat f ⟨Z.shift z p.val, shift z p.val p.property⟩ = (Z.ζ z : ℂ)⁻¹ * m.Shat f p) :
    (d.localize (.inr v)).IsElliptic ∧
      ∃! ε : G.zeroTests T →ₗ[ℂ] individualTarget Z h des,
        a.RealizesAt (π.input T) U ε ∧
        ∃ c : G.zeroTests T →ₗ[ℂ] Z.compactOrbital h,
          (∀ f, (c f).val = (ε f).val + m.θM f) ∧
          (∀ f (p : N.points), H.eval p.val (c f).val = m.Shat f p) ∧
          ∀ f δ, H.pairing δ (c f).val =
            H.byStableHeight (π.input T) U δ f + H.pairing δ (m.θM f) := by
  have exp := germsOn_of_matching (H := H) A fin (T.zeroSpace LinearMap.id) N ih ig g
  exact a.ellipticAt des Z h (π.input T) m D' hm eqs ih (separates_of_dense N.dense) exp
    smooth hc sec row adm bound (π.regular_data T shift cov) hat

end SupplementaryDatum
end Langlands.Stabilization.Geometric
