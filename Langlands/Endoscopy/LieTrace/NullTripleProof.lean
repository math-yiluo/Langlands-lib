import Langlands.Endoscopy.LieTrace.NullTriple
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.Algebra.ReductiveAdjointRank
import Langlands.Algebra.ReductiveCenterProjection
import Langlands.Algebra.AdjointCharacteristicCoefficients
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Null directions, the derived algebra and rational triples -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open Langlands.Algebra LieAlgebra
universe u

namespace NullDirection

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open GroupScheme.Lie in
private lemma center_fixed (hG : IsConnectedReductive G) (g : rationalPoints G)
    (x : Space G) (hx : x ∈ LieAlgebra.center F (Space G)) : conjugation G g x = x := by
  let := hG.smooth
  let := hG.connectedSpace
  let c := finiteCoordinates G
  have hLie : elementCentralizerLie G x.toMul = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    apply (mem_elementCentralizerLie_iff_adjointDifferential c x.toMul y.toMul).2
    change adjointDifferentialLieHom c y (c.equiv (.of (CommRingCat.of F) F) x) = 0
    rw [adjointDifferentialLieHom_apply_bracket, hx y, map_zero]
  obtain ⟨H, j, hj, hclosed⟩ := elementCentralizer_isClosedRepresentable G x.toMul
  let : IsClosedImmersion j.hom.hom.left := hclosed
  have hA : IsAffineHom H.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hft : LocallyOfFiniteType H.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hfull : elementCentralizer G x.toMul = ⊤ :=
    RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j hj hclosed
      (affineCartierSmooth F H hA hft) hLie
  change g ∈ MulAction.stabilizer (rationalPoints G) x
  rw [stabilizer_eq_elementCentralizer G x, hfull]
  trivial

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [CharZero F] in
lemma nilpotent {z : Space G} (hz : NullDirection G z) :
    IsNilpotent (ad F (Space G) z) := by
  classical
  let b := Module.finBasis F (Space G)
  apply (forall_eval_adjointCharacteristicCoefficient_eq_zero_iff b z).mp
  intro i hi
  let p := adjointCharacteristicCoefficient b i
  have hb : Continuous (fun x => (b.repr x : _ → F)) :=
    continuous_pi fun j => IsModuleTopology.continuous_of_linearMap (b.coord j)
  have he := hz (fun x => MvPolynomial.eval (b.repr x) p) (p.continuous_eval.comp hb)
    (fun g x => eval_adjointCharacteristicCoefficient_apply_equiv b i (conjugation G g) x)
  exact he.trans ((forall_eval_adjointCharacteristicCoefficient_eq_zero_iff b 0).mpr
    (by rw [map_zero]; exact ⟨1, pow_one _⟩) i hi)

lemma derived (hG : IsConnectedReductive G) {z : Space G} (hz : NullDirection G z) :
    z ∈ derivedSeries F (Space G) 1 := by
  have : HasCentralRadical F (Space G) := Lie.hasCentralRadical_of_isConnectedReductive G hG
  apply (centerDerivedProjection_apply_eq_zero_iff (k := F) z).mp
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F hn
  let p := l.comp (centerDerivedProjection (k := F) (L := Space G))
  have he := hz p (IsModuleTopology.continuous_of_linearMap p) (fun g x => by
    exact congrArg l (centerDerivedProjection_apply_equiv (conjugation G g) (center_fixed hG g) x))
  exact hl (he.trans (map_zero p))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma triple_of_derived {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [HasCentralRadical F L] {z : L} (hz : z ≠ 0) (hd : z ∈ derivedSeries F L 1)
    (hn : IsNilpotent (ad F L z)) : ∃ h f : L, IsSl2Triple h z f := by
  have hr := HasCentralRadical.radical_eq_center (R := F) (L := L)
  have : IsKilling F (L ⧸ LieAlgebra.center F L) := isKilling_centerQuotient hr
  have : IsKilling F (derivedSeries F L 1) := isKilling_derived_of_radical_eq_center hr
  let w : derivedSeries F L 1 := ⟨z, hd⟩
  have hw : w ≠ 0 := fun he => hz (congrArg Subtype.val he)
  have hw' := (isNilpotent_ad_iff_derivedPart (K := F) (w : L)).mp hn
  rw [derivedPart_coe] at hw'
  obtain ⟨h, f, hsl⟩ := jacobsonMorozov w hw hw'
  refine ⟨h, f, fun he => hsl.h_ne_zero (Subtype.ext he), ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hsl.lie_e_f
  · exact congrArg Subtype.val hsl.lie_h_e_nsmul
  · exact congrArg Subtype.val hsl.lie_h_f_nsmul

end NullDirection

theorem nullTriple : NullTripleStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG z hz h
  have : HasCentralRadical F (Space G) := Lie.hasCentralRadical_of_isConnectedReductive G hG
  exact NullDirection.triple_of_derived hz (h.derived hG) h.nilpotent

end Langlands.Endoscopy.LieTrace
