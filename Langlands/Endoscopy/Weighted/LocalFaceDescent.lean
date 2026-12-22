import Langlands.Endoscopy.Weighted.LocalFaceRow
import Langlands.Endoscopy.Weighted.RelativeRootReflections

/-! # Descent of the local face contribution to its Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel actualDescentLieTop descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie

variable {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)

/-- Transport the ambient quotient to an equal representative before taking
out the class coefficient and discriminant. -/
theorem integral_measureAt {y z : Space G} (e : y = z)
    (dq : Measure (LeftQuotient (stabilizer (rationalPoints G) z)))
    (w : LeftQuotient (stabilizer (rationalPoints G) z) → ℝ)
    {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (dv : Measure V) [dv.IsAddHaarMeasure]
    (Y : LeftQuotient (stabilizer (rationalPoints G) y) → I → V)
    (hw : ∀ g, arthurWeight dv (Y (Quotient.mk _ g)) = w (Quotient.mk _ g)) (a : ℂ) :
    (∫ t, (w t : ℂ) * (a * ((lieDiscriminantFactor F z : ℂ) *
      orbitFunction (rationalPoints G) z (unitTest (lattice M)) t)) ∂dq) =
      a * weightedLieIntegral F (rationalPoints G) y (measureAt e dq) dv Y (unitTest (lattice M)) := by
  subst z
  unfold weightedLieIntegral arthurIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine Quotient.inductionOn t fun g => ?_
  simp only [arthurIntegrand, hw]
  ring

end RationalLie

namespace LocalLieFamily

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (χ : LeviClasses (U.y b) → ℂ)

local notation "R₀" => U.faceRow h ν hs b

/-- The class sum on the face Levi with stabilizer measures pulled back from
those on the ambient orbits and with the given class coefficients. -/
def faceLeviValue : ℂ := (R₀).row.value (U.faceMeasures h ν hs b) χ

theorem faceIntegral_eq_faceLeviValue : U.faceIntegral ν b χ = U.faceLeviValue h ν hs b χ := by
  unfold faceIntegral faceLeviValue LieSumData.value lieClassSum
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨A⟩ := (U.exists_faceMeasures h ν hs b).choose_spec c
  have hw : ∀ g, arthurWeight (R₀).dv (A.Z (Quotient.mk _ g)) =
      U.orbitFaceWeight ν b c (Quotient.mk _ g) := by
    intro g
    obtain ⟨l, t, ht, k, hk, rfl⟩ :=
      (cellDecomposition C.B (C.modelVector h ν) C.redG C.special).factor g
    rw [orbitFaceWeight_mk, mul_assoc]
    exact (congrArg (arthurWeight (R₀).dv) ((R₀).vertices_factor c A.group A.special
      A.stabilizer_eq l ⟨t, ht⟩ ⟨k, hk⟩)).trans ((U.faceRow_weight h ν hs b c l).trans
        (U.faceWeight_factor h ν l ⟨t, ht⟩ ⟨k, hk⟩).symm)
  exact (integral_measureAt C.B (U.facePoint_image h ν hs b c) ((U.measures b).ν c)
    (U.orbitFaceWeight ν b c) (R₀).dv A.Z hw (χ c)).trans
    (congrArg (χ c * ·) (A.term_toral (U.facePoint_cell h ν hs b c).toral))

theorem localBlock_faceLeviValue :
    (U.localBlock b χ).faceValue (InvariantCut.relativeRoots e ρ Set.univ)
      (InvariantCut.inside e ρ (C.direction ν).zeros) (InvariantCut.Direction.positive e (C.direction ν) Set.univ) =
      U.faceLeviValue h ν hs b χ :=
  (U.localBlock_faceValue ν b χ).trans (U.faceIntegral_eq_faceLeviValue h ν hs b χ)

open InvariantCut GMFamily

/-- Descent for the full root row is equivalent to identifying each of the
normalized Levi class sums with the prescribed value for its zero roots. -/
theorem descends_iff_faceLeviValue (hd : LeviDirections ρ S) (he : InvariantFrame ρ e)
    (J : C.invariantCut.Interval → ℂ) :
    (C.invariantCut.fixedRow hd he ⊤).Descends (U.localBlock b χ) J ↔
      ∀ (τ : cocharacterLattice C.P.torus) (ht : S ⊆ (C.direction τ).zeros),
        U.faceLeviValue h τ ht b χ = J ⟨_, ht, (C.direction τ).cut⟩ := by
  have space (τ : cocharacterLattice C.P.torus) (ht : S ⊆ (C.direction τ).zeros) :
      faceSpace (relativeRoots e ρ Set.univ) (inside e ρ S) ((C.direction τ).positive e Set.univ) =
        inside e ρ (C.direction τ).zeros := by
    rw [(C.direction τ).faceSpace_eq e C.invariantCut ht (Set.subset_univ S)
      (InvariantCut.isRootSet_univ hd he), Set.univ_inter]
  constructor
  · intro H τ ht
    exact (U.localBlock_faceLeviValue h τ ht b χ).symm.trans
      (H ⟨_, ht, (C.direction τ).cut⟩ le_top _ ((C.direction τ).positive_face e ht Set.univ)
        (space τ ht))
  · intro H A _ Q hQ hA
    obtain ⟨τ, ht, rfl⟩ := C.exists_face_vector e Q hQ
    have hEq : A = ⟨_, ht, (C.direction τ).cut⟩ :=
      (C.invariantCut.fixedSpaces e).injective (hA.symm.trans (space τ ht))
    subst A
    exact (U.localBlock_faceLeviValue h τ ht b χ).trans (H τ ht)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
