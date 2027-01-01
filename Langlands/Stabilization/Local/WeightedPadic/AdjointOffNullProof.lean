import Langlands.Stabilization.Local.WeightedPadic.AdjointNeighborhood
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrable
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Inductive adjoint density away from the null cone -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology Function
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.Weighted.RationalLie HarmonicAnalysis AdjointDescent
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances

attribute [local instance] ptT2 ptLc ptTd lieT2 lieLc lieTd cont
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace AdjointDescent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma right_haar {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] : dg.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hm : Measure.modularCharacterFun g = 1 :=
    HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one hG g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul, hm, one_smul]

private lemma locally_constant (A : Datum F) : IsLocallyConstant (fun g => (A.χ g : ℂ)) := by
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  have : NonarchimedeanGroup (rationalPoints A.G) := Plancherel.rationalPoints_nonarchimedeanGroup A.G
  apply RankinSelberg.isLocallyConstant_of_continuous_complex_character
  apply Units.continuous_iff.mpr
  refine ⟨A.continuous, ?_⟩
  simpa only [Function.comp_def, map_inv] using A.continuous.comp continuous_inv

variable [CharZero F]

private lemma on_centralizer (A : Datum F)
    (ih : ∀ B : Datum F, Module.finrank F B.V < Module.finrank F A.V → B.Density)
    (x : Space A.G) (hn : ¬ IsNilpotent (LieAlgebra.ad F (Space A.G) x))
    (s : Space A.G) (hs : s.toMul = Lie.semisimpleKernel A.G x.toMul)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (j : H ⟶ A.G) (hj : IsClosedSubgroup j) (hc : (Lie.elementCentralizer A.G s.toMul).IsRepresentedBy j)
    (D : Distribution (Space A.G)) (hD : Cov A.χ D) :
    ∃ Ω : Set (Space A.G), IsClopen Ω ∧ x ∈ Ω ∧ Stable (rationalPoints A.G) Ω ∧
      ∀ b, Kernel A.χ (LieKernel.Regular A.G) b → support (b : Space A.G → ℂ) ⊆ Ω → D b = 0 := by
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := hj.mono_overHom
  have he : IsClosedEmbedding (rationalPoints.map j) := isClosedEmbedding_rationalPointMap F j.hom.hom
  have hss : Lie.IsSemisimpleElement A.G s.toMul := by
    rw [hs]; exact Lie.isSemisimpleElement_semisimpleKernel _ _
  have hH := reductive_of_semisimple A.reductive hss hj hc
  let B : Datum F :=
    { G := H
      reductive := hH
      χ := A.χ.comp (rationalPoints.map j)
      continuous := A.continuous.comp he.continuous
      unitary := fun h => A.unitary (rationalPoints.map j h) }
  have hp : Lie.elementCentralizerLie A.G s.toMul ≠ ⊤ := by
    rw [hs]; exact semisimple_proper x hn
  have hd := ih B (smaller A B s j hj hc hp)
  obtain ⟨U,Ω,hU,hu,hΩ,hw,hx,hr,ho,ht⟩ := neighborhood A.reductive x hn s hs j hj hc
  refine ⟨Ω,hΩ,hx,hw,?_⟩
  intro b hb hsupp
  have := right_haar A.reductive Measure.haar
  have := right_haar hH Measure.haar
  have := isInvInvariant_of_isMulRightInvariant (Measure.haar (G := rationalPoints H))
  refine slice (rationalPoints.map j) he (Lie.targetMapLinear j F)
    (Lie.targetMapLinear_injective j F) (IsModuleTopology.continuous_of_linearMap _)
    (equivariant j) U hU hu Ω hΩ hw hr ho ht A.χ (locally_constant A) Measure.haar Measure.haar
    (LieKernel.Regular A.G) (LieKernel.Regular H) ?_ (B.full_density hd) b hb hsupp D hD
  intro y hy hreg
  exact regular_up hj hc A.reductive y hreg (fun g => ht g ⟨y,hy⟩ ⟨y,hy⟩)

end AdjointDescent

/-- Density on the smaller derived algebras suffices away from the null cone. -/
theorem adjointOffNull : AdjointOffNullStatement := by
  intro F _ _ _ _ _ A ih
  apply A.reduce
  intro f hf hn D hD
  apply glue hf D
  intro x hx
  let s : Space A.G := Additive.ofMul (Lie.semisimpleKernel A.G x.toMul)
  obtain ⟨H,j,hc,hj⟩ := Lie.elementCentralizer_isClosedRepresentable A.G s.toMul
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffineHom H.X.hom := by rw [← j.hom.hom.w]; infer_instance
  have : LocallyOfFiniteType H.X.hom := by rw [← j.hom.hom.w]; infer_instance
  exact on_centralizer A ih x (hn x hx) s rfl j hj hc D hD

end Langlands.Stabilization.Local.WeightedPadic
