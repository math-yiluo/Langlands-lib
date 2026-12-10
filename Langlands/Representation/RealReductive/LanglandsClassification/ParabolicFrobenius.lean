import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra
import Langlands.Representation.RealReductive.ParabolicNilradical
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Frobenius reciprocity for normalized parabolic induction -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (X : GKModule.{u, v, w} R)

private abbrev inductionFrechet := (P.normalizedInduction σ ν).toFrechet

private abbrev inductionModule :=
  let π := inductionFrechet P σ ν
  GKModule.ofRepresentation π (harishChandraKAction R π) (harishChandraLieAction R π)
    (isHarishChandraModuleOf_harishChandra R π)

variable (S : X.Space →ₗ[ℂ] harishChandraSpace P.zeroLevi σ.toFrechet)

/-- The evaluation map on \(X\) yields an intertwiner into normalized induction when
it has the inducing covariance under \(K\cap M\), \(\mathfrak m\), \(\mathfrak a\),
and \(\mathfrak n\). The compact picture of the image of \(x\) is \(k\mapsto S(k^{-1}x)\). -/
def ParabolicFrobeniusStatement : Prop :=
  NormalizedInductionSmoothComparisonStatement.{u, v, w'} →
  IsAdmissibleLC (inductionFrechet P σ ν).action R.maximalCompact →
  (∀ (k : P.zeroLevi.maximalCompact) (x : X.Space),
    S (X.compactAction (P.zeroLeviCompactMap k) x) =
      harishChandraKAction P.zeroLevi σ.toFrechet k (S x)) →
  (∀ (Z : P.zeroLevi.lieAlgebra) (x : X.Space),
    S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
      P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z) x) =
      harishChandraLieAction P.zeroLevi σ.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] Z) (S x)) →
  (∀ (H : P.splitPart) (x : X.Space),
    S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) x) =
      (ν H + (P.rho H : ℂ)) • S x) →
  (∀ (Z : R.lieAlgebra), (Z : 𝔸) ∈ P.nilradical →
    ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) = 0) →
  ∃ T : X.Space →ₗ[ℂ] (inductionModule P σ ν).Space,
    X.IsIntertwiner (inductionModule P σ ν) T ∧ LinearMap.ker T ≤ LinearMap.ker S ∧
      ∀ x : X.Space,
        ⇑((T x).val.val : Lp σ.Space 2 R.maximalCompactHaar) =ᵐ[R.maximalCompactHaar]
          fun k => (S (X.compactAction k⁻¹ x)).val

private def compactFrobeniusFunction (s : X.Space →ₗ[ℂ] σ.Space) :
    X.Space →ₗ[ℂ] C(R.maximalCompact, σ.Space) where
  toFun x :=
    { toFun := fun k => s (X.compactAction k⁻¹ x)
      continuous_toFun := by
        let U := Submodule.span ℂ (Set.range fun k : R.maximalCompact => X.compactAction k x)
        let V := U.map s
        let : Module.Finite ℂ U := X.compatible.1 x
        let : FiniteDimensional ℂ V := by dsimp only [V]; infer_instance
        let f (k : R.maximalCompact) : V :=
          ⟨s (X.compactAction k⁻¹ x), Submodule.mem_map_of_mem
            (Submodule.subset_span (Set.mem_range_self k⁻¹))⟩
        refine continuous_subtype_val.comp (continuous_of_forall_linearMap_comp (f := f) fun ℓ => ?_)
        obtain ⟨L, hL⟩ := ℓ.exists_extend
        rw [← hL]
        exact (X.compatible.2.1 x (L.comp s)).comp continuous_inv }
  map_add' x y := ContinuousMap.ext fun k => by simp
  map_smul' c x := ContinuousMap.ext fun k => by simp

private theorem compactFrobeniusFunction_covariance
    (hK : ∀ (k : P.zeroLevi.maximalCompact) (x : X.Space),
      S (X.compactAction (P.zeroLeviCompactMap k) x) =
        harishChandraKAction P.zeroLevi σ.toFrechet k (S x)) (x : X.Space) :
    P.IsCompactCovariant σ (compactFrobeniusFunction P σ X
      ((harishChandraSpace P.zeroLevi σ.toFrechet).subtype.comp S) x) := by
  intro k m hKm hMm
  let m₀ : P.zeroLevi.maximalCompact := ⟨⟨m, hMm⟩, by
    rw [P.zeroLevi_maximalCompact]
    exact hKm⟩
  change (S (X.compactAction (k * ⟨m, hKm⟩)⁻¹ x)).val =
    σ.action (m₀ : P.zeroLeviSubgroup)⁻¹ (S (X.compactAction k⁻¹ x)).val
  rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  exact congrArg Subtype.val (hK m₀⁻¹ (X.compactAction k⁻¹ x))

private theorem compactFrobeniusFunction_translate
    (s : X.Space →ₗ[ℂ] σ.Space) (x : X.Space)
    (h : P.IsCompactCovariant σ (compactFrobeniusFunction P σ X s x))
    (k : R.maximalCompact) :
    P.compactTranslate ν (k : G) h = compactFrobeniusFunction P σ X s (X.compactAction k x) := by
  ext k'
  rw [compactTranslate_apply_compact]
  change s (X.compactAction (k⁻¹ * k')⁻¹ x) = s (X.compactAction k'⁻¹ (X.compactAction k x))
  rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

private theorem compact_intertwiner_lie
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ρ : Representation ℂ R.maximalCompact E} {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}
    (hY : R.IsGKModule ρ d) (T : X.Space →ₗ[ℂ] E)
    (hT : ∀ k x, ρ k (T x) = T (X.compactAction k x))
    {Z : R.lieAlgebra} (hZ : (Z : 𝔸) ∈ R.compactLieAlgebra) (x : X.Space) :
    T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) = d ((1 : ℂ) ⊗ₜ[ℝ] Z) (T x) := by
  have h₀ : Z ∈ R.realKAlgebra :=
    (R.mem_realKAlgebra).mpr (R.dagger_eq_neg_of_mem_compactLieAlgebra hZ)
  let γ := R.maximalCompactOneParameter h₀
  have hγ := R.isPairTangent_maximalCompactOneParameter h₀
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have h₁ := X.compatible.2.2.1 γ _ hγ x (ℓ.comp T)
  have h₂ := hY.2.2.1 γ _ hγ (T x) ℓ
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (congrArg ℓ (hT (γ t) x)).symm))

/-- A covariant evaluation map into the Harish-Chandra space of the zero Levi
induces the Frobenius map into the smooth compact-finite space of normalized induction. -/
theorem parabolicFrobenius : P.ParabolicFrobeniusStatement σ ν X S := by
  intro hsmooth hadm hK hM hA hN
  let π := inductionFrechet P σ ν
  have hz₀ := Langlands.RealReductive.zeroLeviLieAlgebra.{u, v}
  obtain ⟨represent, hEmbed, hTranslate, hDerivative⟩ := hsmooth 𝔸 G R P σ ν
  let s := (harishChandraSpace P.zeroLevi σ.toFrechet).subtype.comp S
  let ψ := compactFrobeniusFunction P σ X s
  have hCov (x : X.Space) : P.IsCompactCovariant σ (ψ x) :=
    compactFrobeniusFunction_covariance P σ X S hK x
  let T₀ : X.Space →ₗ[ℂ] π.Space :=
    ((ContinuousMap.toLp 2 R.maximalCompactHaar ℂ).toLinearMap.comp ψ).codRestrict
      (P.normalizedInductionSpace σ ν) fun x => P.toLp_mem_normalizedInductionSpace σ ν (hCov x)
  have hT₀ (x : X.Space) : T₀ x = P.compactPictureVector ν (hCov x) := rfl
  have hK₀ (k : R.maximalCompact) (x : X.Space) :
      π.action (k : G) (T₀ x) = T₀ (X.compactAction k x) := by
    change P.normalizedInductionRep σ ν k (T₀ x) = _
    rw [hT₀, P.normalizedInductionRep_compactPictureVector, hT₀]
    exact P.compactPictureVector_congr (compactFrobeniusFunction_translate P σ ν X s x (hCov x) k) _ _
  have hFin (x : X.Space) : T₀ x ∈ harishChandraSpace R π := by
    rw [harishChandraSpace_eq_kFiniteVectors R π hadm, mem_kFiniteVectors_iff]
    let : Module.Finite ℂ
        (Submodule.span ℂ (Set.range fun k : R.maximalCompact => X.compactAction k x)) :=
      X.compatible.1 x
    have hOrbit : (fun k : R.maximalCompact => π.linearRepresentation (k : G) (T₀ x)) =
        T₀ ∘ fun k : R.maximalCompact => X.compactAction k x :=
      funext fun k => hK₀ k x
    rw [hOrbit, Set.range_comp, Submodule.span_image]
    infer_instance
  let T : X.Space →ₗ[ℂ] harishChandraSpace R π := T₀.codRestrict (harishChandraSpace R π) hFin
  have hTK (k : R.maximalCompact) (x : X.Space) :
      harishChandraKAction R π k (T x) = T (X.compactAction k x) :=
    Subtype.ext (hK₀ k x)
  have hAE (x : X.Space) :
      ⇑((T x).val.val : Lp σ.Space 2 R.maximalCompactHaar) =ᵐ[R.maximalCompactHaar] ψ x :=
    P.coeFn_compactPictureVector (hCov x)
  let ev : harishChandraSpace R π →ₗ[ℂ] σ.Space := inducedEvaluationRaw represent
  have hEv (x : X.Space) : ev (T x) = (S x).val := by
    have hRestrict := P.coeFn_normalizedInductionRestrict σ ν (represent (T x))
    have hLp : P.normalizedInductionRestrict σ ν (represent (T x)) =
        ((T x).val.val : Lp σ.Space 2 R.maximalCompactHaar) :=
      congrArg (fun a : π.Space => a.val) (hEmbed (T x))
    rw [hLp] at hRestrict
    have he := Measure.eq_of_ae_eq (hRestrict.symm.trans (hAE x))
      ((P.continuous_of_mem_normalizedInductionSmooth (represent (T x)).prop).comp
        continuous_subtype_val) (ψ x).continuous
    have hOne := congr_fun he (1 : R.maximalCompact)
    change ev (T x) = (S (X.compactAction (1 : R.maximalCompact)⁻¹ x)).val at hOne
    simpa only [inv_one, map_one, Module.End.one_apply] using hOne
  have hLie (Z : R.lieAlgebra) (a : harishChandraSpace R π) :
      harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] Z) a = harishChandraLieOperator R π Z a := by
    rw [harishChandraLieAction_tmul, one_smul]
  have hReal (Z : R.lieAlgebra) (x : X.Space) :
      ev (T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x)) =
        ev (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] Z) (T x)) := by
    have hNil (N : R.lieAlgebra) (hN₀ : (N : 𝔸) ∈ P.nilradical) :
        ev (T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] N) x)) =
          ev (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] N) (T x)) := by
      rw [hEv, hN N hN₀, hLie]
      exact (inducedEvaluationRaw_nil represent hDerivative hN₀ (T x)).symm
    have hSplit (H : P.splitPart) :
        ev (T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) x)) =
          ev (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) (T x)) := by
      rw [hEv, hA H, hLie]
      change (ν H + (P.rho H : ℂ)) • (S x).val =
        inducedEvaluationRaw represent (harishChandraLieOperator R π (P.splitLieMap H) (T x))
      rw [inducedEvaluationRaw_split represent hDerivative]
      exact congrArg ((ν H + (P.rho H : ℂ)) • ·) (hEv x).symm
    have hLevi (M : P.zeroLevi.lieAlgebra) :
        ev (T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz₀ M) x)) =
          ev (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz₀ M) (T x)) := by
      rw [hEv, hM M, hLie, harishChandraLieAction_tmul, one_smul]
      change lieDerivativeFrechet P.zeroLevi σ.toFrechet M (S x).val = _
      rw [← hEv]
      exact (inducedEvaluationRaw_hasLieDerivative represent hDerivative
        hz₀ M (T x)).lieDerivativeFrechet_eq
    obtain ⟨V, hV, K, hK₀', hVK⟩ := Submodule.mem_sup.mp (P.coe_mem_compactComplement_sup Z)
    obtain ⟨N, hN₀, L, hL₀, hNL⟩ := Submodule.mem_sup.mp hV
    let l : P.leviLieSubalgebra := ⟨L, hL₀.1⟩
    let n : R.lieAlgebra := ⟨N, hN₀.1⟩
    let k : R.lieAlgebra := ⟨K, R.compactLieAlgebra_le_lieAlgebra hK₀'⟩
    have hZ : n + P.leviInclusion l + k = Z := by
      apply Subtype.ext
      change N + L + K = (Z : 𝔸)
      rw [hNL, hVK]
    have hL : P.leviInclusion l = P.splitLieMap (P.leviSplitProjection l) +
        P.zeroLeviLieMap hz₀ (P.leviZeroProjection hz₀ l) :=
      P.leviInclusion_eq_split_add_zero hz₀ l
    have hCompact := congrArg ev
      (compact_intertwiner_lie X (isGKModule_harishChandra R π) T hTK (Z := k) hK₀' x)
    rw [hL] at hZ
    rw [← hZ]
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hNil n (P.contractLie_le_nilradical hN₀),
      hSplit, hLevi, hCompact]
  have hRealT (Z : R.lieAlgebra) (x : X.Space) :
      T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) =
        harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] Z) (T x) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_inducedEvaluationRaw_K_eq_zero represent hTranslate hEmbed
    intro k
    change ev (harishChandraKAction R π k (T (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) -
      harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] Z) (T x))) = 0
    rw [map_sub, map_sub, hTK, X.compatible.2.2.2, (isGKModule_harishChandra R π).2.2.2, hTK,
      RealReductiveGroup.harishChandraPair_ad, RealReductiveGroup.pairAdjoint_tmul]
    exact sub_eq_zero.mpr (hReal (R.maximalCompactAdjoint k Z) (X.compactAction k x))
  refine ⟨T, ⟨fun k x => (hTK k x).symm, fun Z x => ?_⟩, ?_, hAE⟩
  · change T (X.lieAction Z x) = harishChandraLieAction R π Z (T x)
    induction Z using TensorProduct.inductionOn with
    | tmul z Z =>
      have hz : z ⊗ₜ[ℝ] Z = z • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, hRealT]
    | add Z Z' hZ hZ' =>
      rw [map_add, LinearMap.add_apply, map_add, hZ, hZ', map_add, LinearMap.add_apply]
  · intro x hx
    have hx₀ : T x = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [← hEv, hx₀]
    exact ev.map_zero

end ParabolicPair
end Langlands.RealReductive
