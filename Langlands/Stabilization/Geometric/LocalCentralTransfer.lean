import Langlands.Stabilization.Geometric.LocalNormFormula
import Langlands.Stabilization.Geometric.LocalProjectedTransfer

/-! # Central characters on the transferred supplementary row -/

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
  {L : SourceLevi X M} {V : StableSpace k} {C₀ : SourceCentre M}

namespace MatchingLevi

variable {e : LocalWeightedDatum M (WeilAt k)} {A : TargetLevi V e.Y}
  {Z : FullCentre e.Y} (N : MatchingLevi L e A)

/-- Translation of ordinary compact transfer on the common regular rows,
with the quotient of the source and auxiliary characters. -/
def MatchesCentre (C₀ : SourceCentre M) (Z : FullCentre e.Y) : Prop :=
  ∀ z : Z.lifts, ∃ w : C₀.Z, ∀ r : N.points, ∀ x : M.tests.Q,
    e.Y.tests.eval (Z.shift z r.val) (e.transfer x) =
      (Z.ζ z : ℂ)⁻¹ * ((C₀.ζ w : ℂ) * e.Y.tests.eval r.val
        (e.transfer (CentralTranslation.invariantMap (C₀.measures w) x)))

set_option maxHeartbeats 600000 in
/-- It suffices to reindex the nonzero transfer factors. The rational
representatives need only have the same translated orbital integrals. -/
theorem matchesCentre_of_coeff
    (hs : ∀ z r, r ∈ N.points → Z.shift z r ∈ N.points)
    (factors : ∀ z : Z.lifts, ∃ w : C₀.Z, ∀ r : N.points,
      let a := e.pair.rows.coeff ⟨r.val, r.property.1⟩
      let b := e.pair.rows.coeff ⟨Z.shift z r.val, (hs z r.val r.property).1⟩
      ∃ σ : ↥a.support ≃ ↥b.support, ∀ p,
        b (σ p).val = (Z.ζ z : ℂ)⁻¹ * ((C₀.ζ w : ℂ) * a p.val) ∧
        M.tests.eval (σ p).val = M.tests.eval (C₀.shift w p.val)) :
    N.MatchesCentre C₀ Z := by
  intro z
  obtain ⟨w, hw⟩ := factors z
  refine ⟨w, fun r x => ?_⟩
  obtain ⟨σ, hσ⟩ := hw r
  let s : e.pair.rows.regular := ⟨r.val, r.property.1⟩
  let t : e.pair.rows.regular := ⟨Z.shift z r.val, (hs z r.val r.property).1⟩
  change e.transfer.dualMap (e.Y.tests.eval t.val) x =
    _ * (_ * e.transfer.dualMap (e.Y.tests.eval s.val) _)
  rw [dualMap_eval e.matchesTests t, dualMap_eval e.matchesTests s,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p hp => (σ ⟨p, hp⟩).val) (fun p hp => (σ ⟨p, hp⟩).property) ?_ ?_ ?_
  · intro p hp q hq he
    exact congrArg Subtype.val (σ.injective (Subtype.ext he))
  · intro q hq
    obtain ⟨p, hp⟩ := σ.surjective ⟨q, hq⟩
    exact ⟨p.val, p.property, congrArg Subtype.val hp⟩
  · intro p hp
    obtain ⟨hb, he⟩ := hσ ⟨p, hp⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, he, hb]
    simp only [smul_eq_mul, mul_assoc]
    exact congrArg (fun y => (Z.ζ z : ℂ)⁻¹ * ((C₀.ζ w : ℂ) *
      (e.pair.rows.coeff s p * y))) (CentralTranslation.invariant_eval (C₀.measures w) p x)

variable {N}

/-- A linear form with the source character on ambient-regular
evaluations has the auxiliary character after transfer. -/
theorem MatchesCentre.transferred (h : N.MatchesCentre C₀ Z)
    (l : Module.Dual ℂ (Dist M.tests))
    (reg : C₀.RegularData L.L.regular (fun p => l (M.tests.eval p)))
    (z : Z.lifts) (r : N.points) :
    l (e.transfer.dualMap (e.Y.tests.eval (Z.shift z r.val))) =
      (Z.ζ z : ℂ)⁻¹ * l (e.transfer.dualMap (e.Y.tests.eval r.val)) := by
  obtain ⟨w, hw⟩ := h z
  let u := CentralTranslation.invariantMap (C₀.measures w)
  have he : e.transfer.dualMap (e.Y.tests.eval (Z.shift z r.val)) =
      (Z.ζ z : ℂ)⁻¹ • ((C₀.ζ w : ℂ) • u.dualMap (e.transfer.dualMap (e.Y.tests.eval r.val))) :=
    LinearMap.ext (hw r)
  rw [he, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  apply congrArg ((Z.ζ z : ℂ)⁻¹ * ·)
  let s : e.pair.rows.regular := ⟨r.val, r.property.1⟩
  rw [dualMap_eval e.matchesTests s, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have ht : u.dualMap (M.tests.eval p) = M.tests.eval (C₀.shift w p) :=
    LinearMap.ext (CentralTranslation.invariant_eval (C₀.measures w) p)
  have hl := reg.law w p (N.regular r p hp)
  rw [map_smul, map_smul, ht, map_smul, hl, smul_eq_mul, smul_eq_mul,
    mul_left_comm, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

end MatchingLevi

namespace SourceCentre

variable {t : LocalTriplet X} {C : ComparisonInputs t L}
  {G : SourceCentre X} {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)
  (H : SourceHeight M) (e : Inclusion G C₀ L)

/-- This uses only the two modified comparison rows and their corrections.
No unmodified representative on the source Levi is needed. -/
theorem ordinaryValue_regularData
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C₀.tests
      (fun p => (C₀.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = C.invariant.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = C.E.integral C.stable (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) (f : G.zeroTests T) :
    C₀.RegularData L.L.regular (fun p => G.ordinaryValue H T C (M.tests.eval p) f) := by
  refine (be.sub bo).uncorrected H.ordinary (weightedDefect C) m.correction
    (C₀.ordinary_compatible H) ?_ f
  intro g p
  have h := m.add_eval_correction g p
  rw [he, ho] at h
  exact h

end SourceCentre

namespace SupplementaryDatum

variable {F : Type} [Field F] [NumberField F] {E : Setting F} {d : E.Datum}
  {v : FinitePlace F} {t : LocalTriplet X} {C : ComparisonInputs t L} {i : C.E.Idx}
  (a : SupplementaryDatum d v (C.E.levi i))
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {H : AuxiliaryHeight (C.E.levi i).Y B} {Z : FullCentre (C.E.levi i).Y}
  {G : SourceCentre X} {Z₀ J : Type} (T : TranslatedUnipotent X Z₀ J)
  (π : AuxiliaryProjection L G (C.E.levi i) H Z)
  {A : TargetLevi V (C.E.levi i).Y} (N : MatchingLevi L (C.E.levi i) A)
  {IE U : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}

include a in
theorem regularAt_transfer (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D.Matched (C.stable i)) (eqs : D.Equations C.invariant.integral IE U)
    (f : G.zeroTests T) (p : Regular (C.E.levi i).Y.φ) :
    regularAt (e := C.E.levi i) H (π.input T) U f p =
      -G.ordinaryValue π.source T C ((C.E.levi i).transfer.dualMap
        ((C.E.levi i).Y.tests.eval p)) f := by
  let δ : stableGeom (C.E.levi i).Y := ⟨_, eval_mem_stableGeom H.fibres p⟩
  have hu (x : stableGeom (C.E.levi i).Y) :=
    (LocalizedLevi.supplementary_eq C i a.loc a.nonprincipal D hm eqs x).trans
      (individualDifference_eq C i x.property)
  have hd := eval_mem_geometricAt (q := H.parameter.index) p
  exact (H.byStableHeight_fibre (π.input T) U δ hd f).symm.trans
    (π.heightTransfer T (weightedDefect C) U hu δ f)

include a in
theorem regularAt_law (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D.Matched (C.stable i)) (eqs : D.Equations C.invariant.integral IE U)
    (tr : N.MatchesCentre C₀ Z) (f : G.zeroTests T)
    (reg : C₀.RegularData L.L.regular (fun p => G.ordinaryValue π.source T C (M.tests.eval p) f))
    (z : Z.lifts) (r : N.points) :
    regularAt (e := C.E.levi i) H (π.input T) U f (Z.shift z r.val) =
      (Z.ζ z : ℂ)⁻¹ * regularAt (e := C.E.levi i) H (π.input T) U f r.val := by
  rw [a.regularAt_transfer T π D hm eqs, a.regularAt_transfer T π D hm eqs, mul_neg]
  exact congrArg Neg.neg (tr.transferred ((G.ordinaryValue π.source T C).flip f) reg z r)

variable {D₀ : HeightChart (rationalPoints (C.E.levi i).Y.J) R}
  [TotallyDisconnectedSpace (rationalPoints (C.E.levi i).Y.J)] (h : H.HeightComparison D₀)
  (m : StableCompactModification N.points (G.zeroTests T) H.orbital (fun p => H.eval p.val))

include a in
set_option maxHeartbeats 800000 in
/-- The full character of the projected correction follows from that of
the ordinary comparison and the translation of compact transfer. -/
theorem theta_mem_of_transfer (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D.Matched (C.stable i)) (eqs : D.Equations C.invariant.integral IE U)
    (tr : N.MatchesCentre C₀ Z)
    (reg : ∀ f, C₀.RegularData L.L.regular (fun p =>
      G.ordinaryValue π.source T C (M.tests.eval p) f))
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D₀)
    (row : ∀ f (p : N.points), m.Sr f p =
      regularAt (e := C.E.levi i) H (π.input T) U f p.val)
    (low : m.LowerPlacements (C.E.levi i)) (b : π.CompactRow T m)
    (f : G.zeroTests T) : m.θM f ∈ Z.orbital h := by
  apply (Z.mem_orbital_iff h smooth (Z.compact_zero hc) _).mpr
  apply Z.equivariant_of_separates N.points (separates_of_dense N.dense)
  intro z p
  have eval (q : N.points) :
      H.eval q.val (m.θM f) = m.Shat f q - regularAt (e := C.E.levi i) H (π.input T) U f q.val := by
    rw [← m.add_eval_θM (low.admissible a f) q, row, add_sub_cancel_left]
  let q : N.points := ⟨Z.shift z p.val, b.shift z p.val p.property⟩
  exact (eval q).trans (by
    dsimp only [q]
    rw [b.translates, a.regularAt_law T π N D hm eqs tr f (reg f) z p, eval p, mul_sub])

end SupplementaryDatum

end Langlands.Stabilization.Geometric
