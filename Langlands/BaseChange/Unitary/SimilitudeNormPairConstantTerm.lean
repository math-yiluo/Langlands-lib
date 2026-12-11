import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.Representation.CuspidalSupport.RationalNormKernelPositiveGenerators

/-! # Constant terms of spherical norm pairs for unramified unitary similitudes

The normalized constant terms of a spherical norm pair along corresponding standard
parabolic subgroups form a spherical norm pair on the standard Levi subgroups, with the same
torus norm. -/

noncomputable section

set_option autoImplicit false

open Filter Topology Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Normalized constant terms of a spherical norm pair are a spherical norm pair on the
corresponding standard Levi subgroups. -/
theorem unramifiedSimilitudeNormPairConstantTerm
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeNormPairConstantTerm D := by
  intro P f φ hfφ
  obtain ⟨hf, hφ, hχ⟩ := hfφ
  let ϖ : Fˣ := GroupScheme.SplitTorusValuation.uniformizerUnit F
  have hϖ := GroupScheme.SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F
  have hyB : Tendsto (fun k : ℕ => D.base.scalar ((ϖ ^ k : Fˣ) : F)) atTop (𝓝 0) := by
    have h := (D.base.scalar_closedEmbedding.continuous.tendsto 0).comp hϖ
    rw [map_zero] at h
    refine h.congr fun k => ?_
    simp [ϖ, Units.val_pow_eq_pow_val]
  let yL : D.extension.Lˣ := Units.map (algebraMap F D.extension.L) ϖ
  have hyL : Tendsto (fun k : ℕ => D.upper.scalar ((yL ^ k : D.extension.Lˣ) : D.extension.L))
      atTop (𝓝 0) := by
    have h := (D.continuous_upperScalarHom.tendsto 0).comp hϖ
    rw [map_zero] at h
    refine h.congr fun k => ?_
    simp [ϖ, yL, Units.val_pow_eq_pow_val, UnramifiedSimilitudeDatum.upperScalarHom]
  have hθB : ∀ k ∈ D.base.K.subgroup, (MonoidHom.id D.base.G) k ∈ D.base.K.subgroup :=
    fun k hk => hk
  have hθU : ∀ k ∈ D.upper.K.subgroup, D.action.toMonoidHom k ∈ D.upper.K.subgroup :=
    fun k hk => D.action_mem_K k hk
  let fP : SchwartzBruhat (D.base.standardLevi P) :=
    ⟨_, D.base.normalizedConstantTerm_mem P (MonoidHom.id D.base.G) hθB f hf⟩
  let φP : SchwartzBruhat (D.upper.standardLevi (D.upperLeviShape P)) :=
    ⟨_, D.upper.normalizedConstantTerm_mem (D.upperLeviShape P) D.action.toMonoidHom hθU φ hφ⟩
  refine ⟨fP, φP, rfl, rfl, ?_⟩
  dsimp only [IsLeviNormPair]
  refine ⟨D.base.mem_biInvariant_of_eq_normalizedConstantTerm P _ hθB f hf fP rfl,
    D.upper.mem_biInvariant_of_eq_normalizedConstantTerm _ _ hθU φ hφ φP rfl, fun χ => ?_⟩
  rw [D.base.leviSatakeTransform_eq_satakeTransform P ϖ hyB _ hθB f hf fP rfl,
    D.upper.leviSatakeTransform_eq_satakeTransform _ yL hyL _ hθU φ hφ φP rfl]
  exact hχ χ

end Langlands.BaseChange.Unitary
