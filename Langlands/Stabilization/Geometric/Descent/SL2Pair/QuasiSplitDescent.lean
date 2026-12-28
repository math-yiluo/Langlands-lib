import Langlands.GroupScheme.Reductive.QuasiSplitProduct
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.CentralizerProof
import Langlands.Stabilization.Geometric.Descent.SL2Pair.TestedQuarterTurn

/-! # Quasi-split descent at the quarter turn and shear -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.EllipticSL2
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

private theorem factor_quasiSplit : IsQuasiSplit (factor ℚ) := by
  have := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of ℚ)
  obtain ⟨p, _⟩ := specialLinearSimplyConnectedPinning ℚ 1
  exact p.isQuasiSplit

private theorem torus_borel {k : Type} [Field k]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (ht : IsTorus T.toGrp) :
    IsBorelSubgroup (𝟙 T.toGrp) := by
  refine ⟨?_, ht.smooth, ht.connectedSpace, isSolvableGroupScheme_of_commutative, ?_⟩
  · change IsClosedImmersion (𝟙 T.X.left)
    infer_instance
  intro B i f hi _ _ _ hf
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  refine ⟨i, hf, ?_⟩
  have he : (i ≫ f) ≫ i = 𝟙 B ≫ i := by rw [Category.assoc, hf, Category.comp_id, Category.id_comp]
  exact Grp.hom_ext _ _ ((cancel_mono i.hom.hom).mp (congrArg (fun g => g.hom.hom) he))

theorem group_quasiSplit : IsQuasiSplit (group ℚ) :=
  factor_quasiSplit.tensor factor_quasiSplit

theorem model_quasiSplit : IsQuasiSplit (model ℚ) := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one⟩
  let T := schemeTorus (-1 : ℚ)
  have ht : IsTorus T.toGrp := WeilGm.normOne_isTorus_of_finite_separable ℚ (Extension (-1 : ℚ))
  refine IsQuasiSplit.tensor ⟨ht.isConnectedReductive_of_fieldSplitting, T.toGrp, 𝟙 _,
    torus_borel T ht, ?_⟩ factor_quasiSplit
  rw [CategoryTheory.Functor.map_id]
  exact torus_borel ((CommGroupScheme.baseChange (toAlgebraicClosure ℚ)).obj T)
    (ht.baseChange (K := AlgebraicClosure ℚ))

attribute [local instance] GeometricTests.partTopology

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}

local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "I₀" => RationalFibre (TrivialQuotient.globalExtension (globalGroup ℚ h hr))
  (D.semisimple (γ₀))

/-- One test pair compares the normalization of these two orbital basis elements. -/
def ShearNormalization (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U) : Prop :=
  ∃ (φ : T.space) (ψ : U.space), (modelSlice hc h hr S hj).ambientGerm D .ordinary φ =
    (modelSlice hc h hr S hj).descendantGerm E .ordinary ψ ∧
    D.invariant (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) φ =
      E.invariant (modelIndex hc h hr S hj hS E) ψ ∧
    E.invariant (modelIndex hc h hr S hj hS E) ψ ≠ 0

namespace RawQuarterTurn

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (ho : RawQuarterTurn hS R f a)
    (hp : f.Projection (q := TrivialQuotient.globalExtension (globalGroup ℚ h hr)) C
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a)

include ho hp hu

theorem endoscopic_distribution (g : (I₀) → T.space →ₗ[ℂ] ℂ) :
    C.aEndEll (γ₀) • D.invariant (γ₀) = quarterTurnSumForm hc h hr S hj hS D
      (Function.update g (d₀) (A.aEndEll (α₀) • R.ordinary (l₀))) := by
  have hG : (globalGroup ℚ h hr).toMultipleGroup.IsQuasiSplit := ⟨(), group_quasiSplit⟩
  have hH : (modelGlobal hc h hr).toMultipleGroup.IsQuasiSplit := ⟨(), model_quasiSplit⟩
  have he : C.aEndEll (γ₀) = C.aEll (γ₀) :=
    DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic (γ₀).1).1) (γ₀).2
  have ha : A.aEndEll (α₀) = A.aEll (α₀) :=
    DFunLike.congr_fun (((coefficientRecursion A).2.2.2.2.1 hH .elliptic (α₀).1).1) (α₀).2
  rw [he, ha]
  exact ho.distribution hp hu g

theorem shearNormalization_iff : ShearNormalization hj hS D E ↔
    D.invariant (γ₀) = R.ordinary (l₀) := by
  constructor
  · rintro ⟨φ, ψ, ht, he, hn⟩
    obtain ⟨u, hf, _, _⟩ := ho.scale hp hu
    have hv : R.ordinary (l₀) φ = E.invariant (α₀) ψ :=
      OrbitalRatios.ordinary_eval (hS := hS) R ht
    rw [hf, LinearMap.smul_apply, smul_eq_mul] at he
    have hu' : (u : ℂ) = 1 := mul_right_cancel₀ hn
      ((congrArg (fun z => (u : ℂ) * z) hv.symm).trans (he.trans (one_mul _).symm))
    rw [hf, hu', one_smul]
  · intro he
    obtain ⟨φ, hφ⟩ : ∃ φ, D.invariant (γ₀) φ ≠ 0 := by
      by_contra! hn
      exact D.invariant_ne_zero (γ₀) (LinearMap.ext hn)
    obtain ⟨ψ, ht⟩ := R.exists_test φ
    have hv : D.invariant (γ₀) φ = E.invariant (α₀) ψ := by
      rw [he]
      exact OrbitalRatios.ordinary_eval R ht
    exact ⟨φ, ψ, ht, hv, hv ▸ hφ⟩

theorem shearNormalization_of_basis
    (hB : R.BasisOn ((modelSlice hc h hr S hj).ordinaryFamily D (γ₀).1)) :
    ShearNormalization hj hS D E :=
  (ho.shearNormalization_iff hp hu).mpr (ho.normalized hp hu hB).2.1

theorem endoscopic_sum (hn : ShearNormalization hj hS D E) (g : (I₀) → ℂ) :
    C.aEndEll (γ₀) =
      quarterTurnSum h hr S hj hS D (Function.update g (d₀) (A.aEndEll (α₀))) := by
  rw [quarterTurnSum_eq hc, Function.update_self]
  obtain ⟨φ, ψ, ht, he, hne⟩ := hn
  have hv : R.ordinary (l₀) φ = E.invariant (α₀) ψ :=
    OrbitalRatios.ordinary_eval (hS := hS) R ht
  have hd := LinearMap.congr_fun (ho.endoscopic_distribution hp hu 0) φ
  simp only [quarterTurnSumForm, LinearMap.coe_mk, AddHom.coe_mk, quarterTurnSum_eq hc,
    Function.update_self, LinearMap.smul_apply, smul_eq_mul, he] at hd
  exact mul_right_cancel₀ hne (hd.trans (congrArg (fun z => A.aEndEll (α₀) * z) hv))

end RawQuarterTurn
end Langlands.Stabilization.Geometric.Descent.SL2Pair
