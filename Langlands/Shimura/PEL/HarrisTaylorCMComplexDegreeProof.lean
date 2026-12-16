import Langlands.Shimura.PEL.HarrisTaylorCMComplexDegreeStatement
import Langlands.Shimura.PEL.HarrisTaylorCMAverageDegreeProof
import Langlands.AbelianScheme.ComplexWeilFormDegreeProof
import Langlands.Shimura.PEL.HarrisComplexPeriodFrames

/-! # Compatibility of the integral period pairing with CM averaging -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization

local notation "All" => (fun _ : ℕ => True)
local notation "tw" => Γ(complexTest.left, ⊤)

theorem complexDegree : ComplexDegreeStatement := by
  intro X P J M hM hnum hcm ρ H q N g hmodel compatibility p hp h hAway u f
  obtain ⟨hq, _, he, hg, hdeg⟩ := hmodel
  have hpolg := polarization_of_average J ρ H hq he
  obtain ⟨ε, hε, hpol⟩ := complexPolarizationRiemann
  obtain ⟨e, hform⟩ := hpol P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality X (u.obj X) J.W.hasDual
    J.W.geometry J.W.inverseBundle J.W.evaluation
  let Ω := e ⟨J.lam, J.pol⟩
  let Ω' := e ⟨g, hpolg⟩
  let ψ := u.normalizedRegularForm ρ f Ω
  refine ⟨Ω, Ω', ?_, ?_, ?_⟩
  · let F := u.unitWeilFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability compatibility J.W.hasDual J.W.geometry J.W.inverseBundle
      J.W.evaluation ρ h ε hε J.lam f Ω (hform ⟨J.lam, J.pol⟩) ψ 1 1 (by intro x y; simp [ψ])
    exact ⟨(splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.geometry
      J.W.inverseBundle J.W.evaluation compatibility (Over.mk (𝟙 ComplexBase))
      (homToHom0 J.lam) M ρ M ψ F).val.2⟩
  case refine_3 =>
    intro R _ _ w
    have : ConnectedSpace (J.W.dual P).X.left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (J.W.dual P).X.hom
    obtain ⟨z⟩ := (inferInstance : Nonempty (J.W.dual P).X.left)
    exact (complexWeilFormDegree P (u.obj X) J.W ε hε g hg Ω'.integralForm
      (hform ⟨g, hpolg⟩) w z).trans (hdeg z)
  let := u.periodModule ρ
  let := u.periodModule_isScalarTower ρ
  let := Tate.finiteAdeleModule X complexTest All h
  let := TateTwist.Divisibility.finiteAdeleModule tw All h
  have := TateTwist.Divisibility.finiteAdeleModule_scalarTower tw All h
  let b := TateTwist.Divisibility.finiteAdeleBasisOf h (complexGeometricExponentialBasis ε hε)
  let t : ℚ →ₗ[ℚ] TateTwist.Divisibility.RationalFull tw :=
    -((b.restrictScalars ℚ).toLinearMap.comp (Algebra.linearMap ℚ (FiniteAdeles ℚ)))
  have ht : Function.Injective t := by
    intro x y hxy
    exact finiteAdeles_algebraMap_injective (b.injective (neg_injective hxy))
  let v := fun x : M => (u.obj X).adelicRationalPeriodEquiv h ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] f x)
  have acts (x y : M) : Tate.rationalHomMap complexTest All (ρ x).asHom (v y) = v (x * y) := by
    dsimp only [v]
    rw [u.adelicRationalPeriodEquiv_naturality, LinearMap.baseChange_tmul,
      ← u.periodModule_smul ρ, ← f.map_smul, smul_eq_mul]
  let E := rationalWeilAlongHom0BilinearMap P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    J.W.hasDual J.W.geometry J.W.inverseBundle J.W.evaluation compatibility complexTest
  have eval (lam : X ⟶ J.W.dual P) (B : ComplexRiemannForm (u.obj X).periodLattice)
      (hB : IsComplexWeilForm P (u.obj X) J.W ε lam B.integralForm) (x y : M) :
      E (homToHom0 lam) All (v x) (v y) = t (u.normalizedRegularForm ρ f B x y) := by
    change E (Rationalization.ofHom lam) All (v x) (v y) = _
    dsimp only [E, v]
    rw [rationalWeilAlongHom0BilinearMap_ofHom,
      ← adelicWeilAlongHomBilinearMap_apply P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.geometry
        J.W.inverseBundle J.W.evaluation compatibility complexTest lam All h,
      adelicWeil_adelicRationalPeriodEquiv P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability compatibility (u.obj X)
        J.W.hasDual J.W.geometry J.W.inverseBundle J.W.evaluation h ε hε lam B.integralForm hB,
      LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
    change b (algebraMap ℚ (FiniteAdeles ℚ) _) = -b (algebraMap ℚ (FiniteAdeles ℚ)
      (-((B.integralForm.baseChange ℚ) (f x) (f y))))
    rw [map_neg, map_neg, neg_neg]
  ext x y
  apply ht
  rw [← eval g Ω' (hform ⟨g, hpolg⟩), LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  let L : Hom0 X (J.W.dual P) →ₗ[ℚ] TateTwist.Divisibility.RationalFull tw :=
    { toFun := fun a => E a All (v x) (v y)
      map_add' := fun a c => rationalWeilAlongHom0BilinearMap_add ..
      map_smul' := fun r a => rationalWeilAlongHom0BilinearMap_smul .. }
  change L (homToHom0 g) = _
  refine (congrArg L he).trans ?_
  rw [map_smul]
  apply congrArg (q • ·)
  simp only [DualWitness.cmAverage, averageForm, map_sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  apply congrArg (H.weight i • ·)
  have hi := rationalWeilAlongHom0BilinearMap_pullback P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.hasDual
    J.W.geometry J.W.geometry J.W.inverseBundle J.W.evaluation J.W.inverseBundle J.W.evaluation
    (J.W.additivity P J.W) compatibility rationalWeilFunctoriality complexTest All
    (ρ (H.basis i)).asHom (homToHom0 J.lam) (v x) (v y)
  rw [acts, acts] at hi
  exact hi.symm.trans (eval J.lam Ω (hform ⟨J.lam, J.pol⟩) _ _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization
