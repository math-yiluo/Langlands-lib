import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariants
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # Ordinary parabolic coinvariants in stages -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {P₀ P : ParabolicPair R}

namespace ParabolicPair

/-- The minimal nilradical is the sum of the standard parabolic nilradical and
that of the minimal parabolic in its zero Levi. -/
theorem StandardFace.nilradical_sup_zeroLevi (hFace : P₀.StandardFace P)
    (hMin : P₀.IsMinimal) :
    P.nilradical ⊔ (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le).nilradical = P₀.nilradical := by
  let H := hFace.inclusion P.regularElement
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  have hNil : P.nilradical =
      ⨆ (α : Module.Dual ℝ P₀.splitPart) (_ : 0 < α H), P₀.rootSpace α := by
    rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber (H := P.regularElement)
      (fun _ hα => hα.2)]
    exact P₀.iSup_positiveLieAdEigenspace_eq H
  apply le_antisymm
  · apply sup_le
    · rw [hNil]
      refine iSup₂_le fun α hα => ?_
      by_cases hBot : P₀.rootSpace α = ⊥
      · rw [hBot]
        exact bot_le
      have hRoot : P₀.IsRoot α := ⟨fun h => by simp [h] at hα, hBot⟩
      have hPos : 0 < α P₀.regularElement := by
        by_contra! hNeg
        have hNeg' := lt_of_le_of_ne hNeg (P₀.isRoot_apply_regularElement_ne_zero hRoot)
        have hOpp : -α ∈ P₀.positiveRoots :=
          ⟨P₀.isRoot_neg hRoot, by simpa only [LinearMap.neg_apply, neg_pos] using hNeg'⟩
        have hNonneg : 0 ≤ (-α) H := hFace.regular_mem (-α) hOpp
        rw [LinearMap.neg_apply, neg_nonneg] at hNonneg
        exact hα.not_ge hNonneg
      exact le_iSup₂ (f := fun β (_ : β ∈ P₀.positiveRoots) => P₀.rootSpace β) α ⟨hRoot, hPos⟩
    · refine iSup₂_le fun β hβ => ?_
      let α := β.comp (P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le)
      have hα := (zeroLeviMinimalPositiveRoots P₀ P hMin hFace.splitPart_le α).mpr ⟨β, hβ, rfl⟩
      rw [P₀.rootSpace_zeroLeviMinimalPair P hMin hFace.splitPart_le hβ.1.1]
      exact le_iSup₂ (f := fun γ (_ : γ ∈ P₀.positiveRoots) => P₀.rootSpace γ) α hα.1
  · refine iSup₂_le fun α hα => ?_
    have hNonneg : 0 ≤ α H := hFace.regular_mem α hα
    rcases hNonneg.eq_or_lt with hZero | hPositive
    · obtain ⟨β, hβ, hEq⟩ := (zeroLeviMinimalPositiveRoots P₀ P hMin hFace.splitPart_le α).mp
        ⟨hα, hZero.symm⟩
      apply le_trans _ (le_sup_right : L.nilradical ≤ _)
      rw [← hEq, ← P₀.rootSpace_zeroLeviMinimalPair P hMin hFace.splitPart_le hβ.1.1]
      exact le_iSup₂ (f := fun γ (_ : γ ∈ L.positiveRoots) => L.rootSpace γ) β hβ
    · apply le_trans _ (le_sup_left : P.nilradical ≤ _)
      rw [hNil]
      exact le_iSup₂ (f := fun β (_ : 0 < β H) => P₀.rootSpace β) α hPositive

end ParabolicPair

namespace GKModule

variable (X : GKModule.{u, v, w} R)

private theorem nilradicalPower_one_eq_span_real (Q : ParabolicPair R) :
    X.nilradicalPower Q 1 = Submodule.span ℂ {y | ∃ (Z : R.lieAlgebra), (Z : 𝔸) ∈ Q.nilradical ∧
      ∃ x : X.Space, y = X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x} := by
  let W := Submodule.span ℂ {y | ∃ (Z : R.lieAlgebra), (Z : 𝔸) ∈ Q.nilradical ∧
    ∃ x : X.Space, y = X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x}
  apply le_antisymm
  · rw [nilradicalPower_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, x, _, rfl⟩
    change X.lieAction Z x ∈ W
    obtain ⟨z, rfl⟩ := hZ
    induction z using TensorProduct.inductionOn with
    | tmul c Z =>
      rw [LinearMap.baseChange_tmul, Submodule.subtype_apply]
      have hT : c ⊗ₜ[ℝ] Z.val = c • ((1 : ℂ) ⊗ₜ[ℝ] Z.val) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hT, map_smul, LinearMap.smul_apply]
      exact W.smul_mem c (Submodule.subset_span ⟨Z.val, Z.property, x, rfl⟩)
    | add z z' hz hz' =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact W.add_mem hz hz'
  · apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, x, rfl⟩
    exact X.lieAction_mem_nilradicalPower_one Q (Q.one_tmul_mem_complexNilradical hZ) x

/-- Taking ordinary coinvariants for the minimal parabolic in the zero Levi
of a standard parabolic gives ordinary minimal-parabolic coinvariants. -/
def ParabolicCoinvariantsInStagesStatement (X : GKModule.{u, v, w} R) : Prop :=
  ∀ (P₀ P : ParabolicPair R) (hMin : P₀.IsMinimal) (hFace : P₀.StandardFace P),
    let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
    let U := X.nilradicalPower P 1
    let V := X.nilradicalPower P₀ 1
    ∃ p : (X.Space ⧸ U) →ₗ[ℂ] (X.Space ⧸ V),
      Function.Surjective p ∧ (∀ x, p (U.mkQ x) = V.mkQ x) ∧
      LinearMap.ker p = Submodule.span ℂ {y | ∃ (Z : P.zeroLevi.lieAlgebra),
        (Z : 𝔸) ∈ L.nilradical ∧ ∃ q : X.Space ⧸ U,
          y = X.nilradicalQuotientLevi P
            ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviToLevi Langlands.RealReductive.zeroLeviLieAlgebra Z) q}

set_option maxHeartbeats 600000 in
theorem parabolicCoinvariantsInStages : X.ParabolicCoinvariantsInStagesStatement := by
  intro P₀ P hMin hFace L U V
  have hNil : P.nilradical ⊔ L.nilradical = P₀.nilradical := hFace.nilradical_sup_zeroLevi hMin
  have hNilLe : P.nilradical ≤ P₀.nilradical := hNil ▸ le_sup_left
  have hLeviNilLe : L.nilradical ≤ P₀.nilradical := hNil ▸ le_sup_right
  have hLe : U ≤ V := by
    change X.nilradicalPower P 1 ≤ X.nilradicalPower P₀ 1
    rw [X.nilradicalPower_one_eq_span_real, X.nilradicalPower_one_eq_span_real]
    apply Submodule.span_mono
    rintro y ⟨Z, hZ, x, hy⟩
    exact ⟨Z, hNilLe hZ, x, hy⟩
  let p := Submodule.factor hLe
  refine ⟨p, ?_, Submodule.factor_mk hLe, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective V y
    exact ⟨U.mkQ x, Submodule.factor_mk hLe x⟩
  have hKer : LinearMap.ker p = V.map U.mkQ := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    rw [LinearMap.mem_ker, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · exact Submodule.mem_map_of_mem
    · rintro ⟨y, hy, hyx⟩
      have hEq : V.mkQ y = V.mkQ x := congrArg p hyx
      exact (Submodule.Quotient.mk_eq_zero V).mp (hEq.symm.trans ((Submodule.Quotient.mk_eq_zero V).mpr hy))
  rw [hKer]
  change (X.nilradicalPower P₀ 1).map U.mkQ = _
  rw [X.nilradicalPower_one_eq_span_real, Submodule.map_span]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨_, ⟨Z, hZ, x, rfl⟩, rfl⟩
    rw [← hNil] at hZ
    obtain ⟨A, hA, B, hB, hZ⟩ := Submodule.mem_sup.mp hZ
    let A' : R.lieAlgebra := ⟨A, by
      rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hA
      exact hA.1⟩
    let B' : P.zeroLevi.lieAlgebra := ⟨B, by
      rw [L.nilradical_eq_lieAlgebra_inf_contractionSpace] at hB
      exact hB.1⟩
    have hEq : Z = A' + P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra B' :=
      Subtype.ext hZ.symm
    have hZero : U.mkQ (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] A') x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (X.lieAction_mem_nilradicalPower_one P (P.one_tmul_mem_complexNilradical hA) x)
    rw [hEq, TensorProduct.tmul_add, map_add, LinearMap.add_apply, map_add, hZero, zero_add]
    exact Submodule.subset_span ⟨B', hB, U.mkQ x, rfl⟩
  · rintro _ ⟨B, hB, q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    apply Submodule.subset_span
    exact ⟨_, ⟨P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra B,
      hLeviNilLe hB, x, rfl⟩, rfl⟩

end GKModule

end Langlands.RealReductive
