import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantCharactersInStages
import Langlands.Representation.RealReductive.LanglandsClassification.SplitCoinvariantSpectrum

/-! # Ordinary coinvariants and their scalar quotients as zero Levi modules -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean
open Langlands.Algebra.LieCentralRadical (baseChangeHom baseChangeHom_tmul)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R) (P : ParabolicPair R)

private abbrev zeroLeviComplexInclusion :
    P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  baseChangeHom (K := ℂ) (P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra)

private def zeroLeviCompactToLevi : P.zeroLevi.maximalCompact →* P.compactLevi where
  toFun k := ⟨P.zeroLeviCompactMap k, k.val.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem complexLeviInclusion_zeroLevi (Z : P.zeroLevi.complexLieAlgebra) :
    P.complexLeviInclusion
      (baseChangeHom (K := ℂ) (P.zeroLeviToLevi Langlands.RealReductive.zeroLeviLieAlgebra) Z) =
        zeroLeviComplexInclusion P Z := by
  refine TensorProduct.inductionOn Z (fun _ _ => rfl) ?_
  intro Z W hz hw
  rw [map_add, map_add, map_add, hz, hw]

private theorem zeroLeviComplexInclusion_adjoint (k : P.zeroLevi.maximalCompact)
    (Z : P.zeroLevi.complexLieAlgebra) :
    R.pairAdjoint (P.zeroLeviCompactMap k) (zeroLeviComplexInclusion P Z) =
      zeroLeviComplexInclusion P (P.zeroLevi.pairAdjoint k Z) := by
  refine TensorProduct.inductionOn Z ?_ ?_
  · intro c Z
    simp only [zeroLeviComplexInclusion, baseChangeHom_tmul, RealReductiveGroup.pairAdjoint_tmul]
    apply congrArg (fun A : R.lieAlgebra => c ⊗ₜ[ℝ] A)
    apply Subtype.ext
    rfl
  · intro Z W hz hw
    rw [map_add, map_add, map_add, map_add, hz, hw]

private theorem zeroLeviCompactMap_continuous : Continuous P.zeroLeviCompactMap := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

private theorem zeroLeviComplexInclusion_tangent {γ : ℝ → P.zeroLevi.maximalCompact}
    {Z : P.zeroLevi.complexLieAlgebra} (h : P.zeroLevi.IsPairTangent γ Z) :
    R.IsPairTangent (fun t => P.zeroLeviCompactMap (γ t)) (zeroLeviComplexInclusion P Z) := by
  obtain ⟨hOne, A, rfl, hDeriv⟩ := h
  refine ⟨?_, P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra A, rfl, hDeriv⟩
  change P.zeroLeviCompactMap (γ 0) = 1
  rw [hOne, map_one]

local notation "Q" => X.Space ⧸ X.nilradicalPower P 1

private theorem nilradicalQuotientZeroLeviLie_mk (Z : P.zeroLevi.complexLieAlgebra)
    (a : X.Space) :
    X.nilradicalQuotientZeroLeviLie P Z (Submodule.Quotient.mk a : Q) =
      Submodule.Quotient.mk (X.lieAction (zeroLeviComplexInclusion P Z) a) := by
  change Submodule.Quotient.mk (X.lieAction (P.complexLeviInclusion _) a) = _
  exact congrArg (fun B => (Submodule.Quotient.mk (X.lieAction B a) : Q))
    (complexLeviInclusion_zeroLevi P Z)

private theorem nilradicalCoinvariants_compatible :
    P.zeroLevi.IsGKModule ((X.nilradicalQuotientCompactLevi P).comp (zeroLeviCompactToLevi P))
      (X.nilradicalQuotientZeroLeviLie P) := by
  let N := X.nilradicalPower P 1
  let κ := (X.nilradicalQuotientCompactLevi P).comp (zeroLeviCompactToLevi P)
  let π := X.nilradicalQuotientZeroLeviLie P
  have hK (k : P.zeroLevi.maximalCompact) (a : X.Space) :
      κ k (N.mkQ a) = N.mkQ (X.compactAction (P.zeroLeviCompactMap k) a) := rfl
  have hLie (Z : P.zeroLevi.complexLieAlgebra) (a : X.Space) :
      π Z (N.mkQ a) = N.mkQ (X.lieAction (zeroLeviComplexInclusion P Z) a) :=
    X.nilradicalQuotientZeroLeviLie_mk P Z a
  refine ⟨fun q => ?_, fun q ℓ => ?_, fun γ Z hγ q ℓ => ?_, fun k Z q => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N q
    have : FiniteDimensional ℂ (FiniteVectors.orbitSpan X.compactAction a) := X.compatible.1 a
    have hLe : FiniteVectors.orbitSpan κ (N.mkQ a) ≤
        (FiniteVectors.orbitSpan X.compactAction a).map N.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change κ k (N.mkQ a) ∈ _
      rw [hK]
      exact Submodule.mem_map_of_mem
        (FiniteVectors.action_mem_orbitSpan X.compactAction (P.zeroLeviCompactMap k) a)
    exact Submodule.finiteDimensional_of_le hLe
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N q
    change Continuous (fun k : P.zeroLevi.maximalCompact => ℓ (κ k (N.mkQ a)))
    simp only [hK]
    exact (X.compatible.2.1 a (ℓ.comp N.mkQ)).comp (zeroLeviCompactMap_continuous P)
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N q
    change HasDerivAt (fun t => ℓ (κ (γ t) (N.mkQ a))) (ℓ (π Z (N.mkQ a))) 0
    simp only [hK, hLie]
    exact X.compatible.2.2.1 (fun t => P.zeroLeviCompactMap (γ t))
      (zeroLeviComplexInclusion P Z) (zeroLeviComplexInclusion_tangent P hγ) a (ℓ.comp N.mkQ)
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N q
    change κ k (π Z (N.mkQ a)) = π (P.zeroLevi.pairAdjoint k Z) (κ k (N.mkQ a))
    rw [hLie, hK, hK, hLie, X.compatible.2.2.2, RealReductiveGroup.harishChandraPair_ad,
      zeroLeviComplexInclusion_adjoint]

/-- Ordinary parabolic coinvariants with their compact and infinitesimal zero Levi actions. -/
def zeroLeviCoinvariantModule : GKModule.{u, v, w} P.zeroLevi where
  Space := Q
  compactAction := (X.nilradicalQuotientCompactLevi P).comp (zeroLeviCompactToLevi P)
  lieAction := X.nilradicalQuotientZeroLeviLie P
  compatible := X.nilradicalCoinvariants_compatible P

theorem zeroLeviCoinvariantModule_compactAction (k : P.zeroLevi.maximalCompact) (q : Q) :
    (X.zeroLeviCoinvariantModule P).compactAction k q =
      X.nilradicalQuotientCompactLevi P ⟨P.zeroLeviCompactMap k, k.val.prop⟩ q :=
  rfl

private theorem commute_split_levi (H : P.splitPart) (Z : P.zeroLevi.complexLieAlgebra) :
    Commute (X.nilradicalQuotientZeroLeviLie P Z) (X.nilradicalQuotientSplit P H) := by
  let A := (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H
  have hBracket : ⁅zeroLeviComplexInclusion P Z, A⁆ = 0 := by
    refine TensorProduct.inductionOn Z ?_ ?_
    · intro c Z
      dsimp only [A]
      rw [zeroLeviComplexInclusion, baseChangeHom_tmul, LieAlgebra.ExtendScalars.bracket_tmul]
      have h := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp Z.prop).1.2 H H.prop
      have hReal : ⁅P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z, P.splitLieMap H⁆ =
          0 := by
        apply Subtype.ext
        change (Z : 𝔸) * H - (H : 𝔸) * Z = 0
        exact sub_eq_zero.mpr h.eq
      rw [hReal, TensorProduct.tmul_zero]
    · intro Z W hz hw
      rw [map_add, add_lie, hz, hw, add_zero]
  have hComm : Commute (X.lieAction (zeroLeviComplexInclusion P Z)) (X.lieAction A) := by
    show _ * _ = _ * _
    apply sub_eq_zero.mp
    rw [← Ring.lie_def, ← LieHom.map_lie, hBracket, map_zero]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply, Module.End.mul_apply, Submodule.mkQ_apply,
    nilradicalQuotientSplit_mk, nilradicalQuotientZeroLeviLie_mk]
  exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun hComm.eq a)

private theorem commute_split_compact (H : P.splitPart) (k : P.zeroLevi.maximalCompact) :
    Commute ((X.zeroLeviCoinvariantModule P).compactAction k)
      (X.nilradicalQuotientSplit P H) := by
  let kₗ : P.compactLevi := ⟨P.zeroLeviCompactMap k, k.val.prop⟩
  refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_)
  change X.nilradicalQuotientCompactLevi P kₗ
      (X.nilradicalQuotientSplit P H (Submodule.Quotient.mk a)) =
    X.nilradicalQuotientSplit P H (X.nilradicalQuotientCompactLevi P kₗ (Submodule.Quotient.mk a))
  simp only [nilradicalQuotientSplit_mk, nilradicalQuotientCompactLevi_mk]
  exact congrArg Submodule.Quotient.mk (X.compactAction_lieAction_splitPart P k.val.prop.1 H a)

private theorem splitCharacterRelations_invariant (ν : P.ComplexDual) (T : Module.End ℂ Q)
    (hComm : ∀ H, Commute T (X.nilradicalQuotientSplit P H)) :
    X.splitCharacterRelations P ν ≤ (X.splitCharacterRelations P ν).comap T := by
  let c (H : P.splitPart) := ν H + (P.rho H : ℂ)
  let E (H : P.splitPart) : Module.End ℂ Q :=
    X.nilradicalQuotientSplit P H - c H • LinearMap.id
  let D := X.splitCharacterRelations P ν
  refine iSup_le fun H => (LinearMap.range_le_iff_comap.mpr (Submodule.eq_top_iff'.mpr ?_))
  intro q
  change T (E H q) ∈ D
  have hEq : T (E H q) = E H (T q) := by
    dsimp only [E]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.id_apply, map_sub, map_smul,
      ← Module.End.mul_apply, (hComm H).eq, Module.End.mul_apply]
  rw [hEq]
  exact le_iSup (fun A => LinearMap.range (E A)) H ⟨T q, rfl⟩

private def splitCharacterStableRelations (ν : P.ComplexDual) :
    GKStableSubspaces (X.zeroLeviCoinvariantModule P).compactAction
      (X.zeroLeviCoinvariantModule P).lieAction :=
  ⟨X.splitCharacterRelations P ν,
    fun k _ h => X.splitCharacterRelations_invariant P ν _ (fun H => X.commute_split_compact P H k) h,
    fun Z _ h => X.splitCharacterRelations_invariant P ν _ (fun H => X.commute_split_levi P H Z) h⟩

/-- The zero Levi module obtained by imposing a normalized split character
on the ordinary parabolic coinvariants. -/
def splitCharacterCoinvariantModule (ν : P.ComplexDual) : GKModule.{u, v, w} P.zeroLevi :=
  (X.zeroLeviCoinvariantModule P).quotient (X.splitCharacterStableRelations P ν)

theorem isIntertwiner_splitCharacterCoinvariantModule_mkQ (ν : P.ComplexDual) :
    (X.zeroLeviCoinvariantModule P).IsIntertwiner (X.splitCharacterCoinvariantModule P ν)
      (X.splitCharacterRelations P ν).mkQ :=
  (X.zeroLeviCoinvariantModule P).isIntertwiner_mkQ (X.splitCharacterStableRelations P ν)

end Langlands.RealReductive.GKModule
