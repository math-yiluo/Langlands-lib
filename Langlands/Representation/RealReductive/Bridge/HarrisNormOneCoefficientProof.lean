import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientStatement
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientEligibleType
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Hilbert realization of the Harris norm-one coefficient -/

noncomputable section

open NumberField
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Finite coordinates give the coefficient action on a Hilbert space, and
every vector in this action is smooth and compact-finite. -/
theorem harrisNormOneCoefficient : HarrisNormOneCoefficientStatement.{u,v,w,a} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  let ξ := ℂ ⊗[L] W
  let m := Module.finrank ℂ ξ
  let b := Module.finBasis ℂ ξ
  let V := EuclideanSpace ℂ (Fin m)
  let e : ξ ≃ₗ[ℂ] V := b.equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
  let r : Representation ℂ R.zeroGroup V :=
    ((e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp (D.coefficientRepresentation ρ)).comp
      R.zeroGroup.subtype
  let rC : R.zeroGroup →* (V →L[ℂ] V) := {
    toFun g := (r g).toContinuousLinearMap
    map_one' := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_one r) x
    map_mul' g h := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_mul r g h) x }
  have hr (g : R.zeroGroup) (x : V) :
      rC g x = e (D.coefficientRepresentation ρ g.val (e.symm x)) := rfl
  have hC : IsContinuousRepresentation rC := by
    let c (p : R.zeroGroup × V) (i : Fin m) :=
      ∑ j : Fin m, b.coord i (D.coefficientRepresentation ρ p.1.val (b j)) * WithLp.ofLp p.2 j
    have hc : Continuous c := by
      refine continuous_pi fun i => continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
      · exact (continuous_coefficientRepresentation_apply D ρ (b j) (b.coord i)).comp
          (continuous_subtype_val.comp continuous_fst)
      · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
    have heq : (fun p : R.zeroGroup × V => rC p.1 p.2) = fun p => WithLp.toLp 2 (c p) := by
      funext p
      ext i
      rw [hr]
      change b.equivFun (D.coefficientRepresentation ρ p.1.val (e.symm p.2)) i = c p i
      have hsum : e.symm p.2 = ∑ j : Fin m, WithLp.ofLp p.2 j • b j := by
        change b.equivFun.symm (WithLp.ofLp p.2) = _
        exact Module.Basis.equivFun_symm_apply _ _
      rw [hsum, map_sum, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, map_smul]
        exact mul_comm _ _
    unfold IsContinuousRepresentation
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp hc
  let realization : HilbertRepresentation.{w,0} R.zeroGroup := {
    Space := V
    action := rC
    continuous_action := hC }
  have hfd : FiniteDimensional ℂ realization.Space := by
    change FiniteDimensional ℂ V
    infer_instance
  have : FiniteDimensional ℂ realization.toFrechet.Space := hfd
  have hadm : IsAdmissibleLC realization.toFrechet.action S.maximalCompact := by
    intro d τ _
    infer_instance
  have hfinite :
      kFiniteVectors realization.toFrechet.linearRepresentation S.maximalCompact = ⊤ := by
    apply top_unique
    intro x _
    rw [mem_kFiniteVectors_iff]
    infer_instance
  have hfull : harishChandraSpace S realization.toFrechet = ⊤ := by
    unfold harishChandraSpace
    rw [inf_eq_left.mpr (kFiniteVectors_le_smoothVectorsFrechet S realization.toFrechet hadm),
      hfinite]
  refine ⟨realization, e.symm, hfd, ?_, hfull,
    harishChandraModuleExists _ _ S realization.toFrechet⟩
  intro g x
  change e.symm (rC g x) = _
  rw [hr, e.symm_apply_apply]

end Langlands.RealReductive.Bridge
