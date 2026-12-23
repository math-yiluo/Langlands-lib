import Langlands.Endoscopy.Nonstandard.OrbitMeasuresReduction
import Langlands.Endoscopy.Weighted.CoverMeasures

/-! # Orbit measures from the exponential chart and quotient measures -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

namespace OrbitMeasuresReductionProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The stabilizer of a regular point is commutative: it is the group of rational
points of a torus. -/
theorem stabilizer_comm {x : Space G} (hx : RationalLie.RegularTorus x)
    (a b : stabilizer (rationalPoints G) x) : a * b = b * a := by
  obtain ⟨_, S, t, ht, hr⟩ := hx
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ ht.1
  obtain ⟨f, _⟩ := (RationalLie.stabilizerStatement G x).2 t ht.2.1 hr
  let : IsCommMonObj S.toGrp.X := S.comm
  apply f.symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- Every left-invariant measure on the stabilizer of a regular point is
right-invariant. -/
theorem stabilizer_right {x : Space G} (hx : RationalLie.RegularTorus x)
    (dt : Measure (stabilizer (rationalPoints G) x)) [dt.IsMulLeftInvariant] :
    dt.IsMulRightInvariant := ⟨fun y => by
  have h : (fun z : stabilizer (rationalPoints G) x => z * y) = fun z => y * z :=
    funext fun z => stabilizer_comm G hx z y
  rw [h, map_mul_left_eq_self]⟩

/-- The stabilizer of any point carries a Haar measure. -/
theorem stabilizer_haar (x : Space G) :
    ∃ dt : Measure (stabilizer (rationalPoints G) x), dt.IsHaarMeasure := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_locallyCompactSpace F G
  have hx := (RationalLie.stabilizerStatement G x).1
  let : LocallyCompactSpace (stabilizer (rationalPoints G) x) :=
    hx.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨Measure.haar, inferInstance⟩

end OrbitMeasuresReductionProof

open OrbitMeasuresReductionProof

/-- Regular rational points of pinned toral classes, Haar measures in the
exponential chart of a regular centralizer and the descent of connected
reductivity give orbit measures with every prescribed centralizer Lie measure. -/
theorem orbitMeasuresReduction : OrbitMeasuresReductionStatement := by
  intro hReps hExp hDesc F K _ _ _ _ _ _ _ _ _ A dg X hX Y hY
  have hreg : LieKernel.Regular A.group Y := (hReps A X hX).1 Y hY
  have hG : IsConnectedReductive A.group := hDesc A.group A.pin.isConnectedReductive
  have hE := hExp A.group Y hreg
  have key : ∀ dV : Measure (centralizerLie A Y), dV.IsAddHaarMeasure →
      ∃ m : OrbitMeasures dg Y, m.dV = dV := by
    intro dV hdV
    obtain ⟨dt, ⟨hdt, hexp⟩, -⟩ := hE.2.1 dV hdV
    have := stabilizer_right A.group hreg dt
    have : dg.val.IsHaarMeasure := dg.property
    obtain ⟨dq, hq⟩ := RationalLie.quotient_exists hG dg.val Y dt
    exact ⟨⟨dV, hdV, dt, hdt, hexp, dq, hq⟩, rfl⟩
  refine ⟨?_, key⟩
  obtain ⟨dt, hdt⟩ := stabilizer_haar A.group Y
  obtain ⟨dV, ⟨hdV, -⟩, -⟩ := hE.1 dt hdt
  exact ⟨(key dV hdV).choose⟩

end Langlands.Endoscopy.Nonstandard
