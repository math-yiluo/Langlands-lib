import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.CompactLieTraceCasimir

/-! # Compact transfer from a regular element of a common Cartan -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open private Langlands.RealReductive.VoganThetaParabolic.grading_eigenspace from Langlands.Representation.RealReductive.VoganThetaLeviInnerType

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- The complex compact algebra inclusion from the real Levi. -/
def compactLieInclusion : Q.levi.group.kAlgebra →ₗ⁅ℂ⁆ R.kAlgebra where
  toLinearMap := (Q.levi.complexInclusion.toLinearMap.comp
    Q.levi.group.kAlgebra.toSubmodule.subtype).codRestrict R.kAlgebra.toSubmodule
      fun X => Q.levi.map_kAlgebra X X.2
  map_lie' := fun {X Y} => Subtype.ext (LieHom.map_lie Q.levi.complexInclusion X Y)

theorem compactLieInclusion_injective : Function.Injective Q.compactLieInclusion :=
  fun _ _ h => Subtype.ext (Q.leviInclusion_injective (congrArg Subtype.val h))

theorem mem_noncompactNilradical_iff (X : R.complexLieAlgebra) :
    X ∈ Q.noncompactNilradical ↔ X ∈ Q.ambientNilradical ∧ R.complexLieCartan X = -X := by
  change (_ ∧ X ∈ LinearMap.ker _) ↔ _
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  rfl

theorem pairAdjoint_mem_noncompactNilradical (k : Q.levi.group.maximalCompact)
    (Y : R.complexLieAlgebra) (hY : Y ∈ Q.noncompactNilradical) :
    R.pairAdjoint (Q.levi.compactInclusion k) Y ∈ Q.noncompactNilradical := by
  rw [Q.mem_noncompactNilradical_iff] at hY ⊢
  obtain ⟨⟨Y, hY, rfl⟩, ht⟩ := hY
  refine ⟨⟨Q.parabolicAdjoint k Y, Q.ad_mem_nilradical k Y hY, rfl⟩, ?_⟩
  rw [pairAdjoint_eq_complexAdjoint, R.complexLieCartan_adjoint,
    (R.mem_maximalCompact _).mp (Q.levi.compactInclusion k).2, ht, map_neg]

theorem lie_mem_noncompactNilradical (H : Q.levi.group.kAlgebra)
    (Y : R.complexLieAlgebra) (hY : Y ∈ Q.noncompactNilradical) :
    ⁅Q.levi.complexInclusion H, Y⁆ ∈ Q.noncompactNilradical := by
  rw [Q.mem_noncompactNilradical_iff] at hY ⊢
  obtain ⟨⟨Y, hY, rfl⟩, ht⟩ := hY
  refine ⟨⟨⁅Q.leviToLie H, Y⁆, Q.lie_mem_nilradical _ _ hY, rfl⟩, ?_⟩
  rw [LieEquiv.map_lie, ht, R.mem_kAlgebra_iff_complexLieCartan.mp (Q.levi.map_kAlgebra H H.2),
    lie_neg]

variable {Q} {T : LieSubalgebra ℂ Q.levi.group.kAlgebra} {U : LieSubalgebra ℂ R.kAlgebra}
  (e : T ≃ₗ[ℂ] U)
  (he : ∀ H : T, ((e H : R.kAlgebra) : R.complexLieAlgebra) =
    Q.levi.complexInclusion (H : Q.levi.group.kAlgebra))

include he in
theorem compactWeightSpace_map {α : Module.Dual ℂ T} {Y : Q.levi.group.kAlgebra}
    (hY : Y ∈ cartanWeightSpace T.toSubmodule α) :
    Q.compactLieInclusion Y ∈ cartanWeightSpace U.toSubmodule (α.comp e.symm.toLinearMap) := by
  intro H
  obtain ⟨X, rfl⟩ := e.surjective H
  have hX : (e X : R.kAlgebra) = Q.compactLieInclusion (X : Q.levi.group.kAlgebra) :=
    Subtype.ext (he X)
  change ⁅(e X : R.kAlgebra), Q.compactLieInclusion Y⁆ = α (e.symm (e X)) • Q.compactLieInclusion Y
  rw [hX, ← LieHom.map_lie, hY X, map_smul, e.symm_apply_apply]

include he in
theorem regular_of_ambient {Z : U}
    (hz : ∀ α : Module.Dual ℂ U, α ≠ 0 → cartanWeightSpace U.toSubmodule α ≠ ⊥ →
      (α Z).im = 0 ∧ (α Z).re ≠ 0)
    (α : Module.Dual ℂ T) (ha : α ≠ 0) (hb : cartanWeightSpace T.toSubmodule α ≠ ⊥) :
    (α (e.symm Z)).im = 0 ∧ (α (e.symm Z)).re ≠ 0 := by
  apply hz (α.comp e.symm.toLinearMap)
  · intro h
    apply ha
    ext X
    simpa using DFunLike.congr_fun h (e X)
  · obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    intro h
    have hmem := compactWeightSpace_map e he hY
    rw [h, Submodule.mem_bot] at hmem
    exact hn (Q.compactLieInclusion_injective (hmem.trans (map_zero _).symm))

/-- The initial grading already has the desired strict signs on the compact
part of the nilradical, even when it is singular on the compact Levi. -/
theorem positive_on_nilradical_of_grading (Z : U)
    (hZ : ((Z : R.kAlgebra) : R.complexLieAlgebra) = Q.gradingElement)
    (α : Module.Dual ℂ U) (Y : R.kAlgebra) (hY : Y ∈ cartanWeightSpace U.toSubmodule α)
    (hn : Y ≠ 0) (hu : (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical) : 0 < (α Z).re := by
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra Q.gradingElement
  have hp : Q.ambientNilradical = ⨆ c : {c : ℝ // 0 < c}, D.eigenspace (c.val : ℂ) := by
    simpa only [ambientNilradical, nilradical, D, Q.grading_eigenspace] using Q.compactGrading.choose_spec.2.2
  have ha : D Y = α Z • (Y : R.complexLieAlgebra) := by
    change ⁅Q.gradingElement, (Y : R.complexLieAlgebra)⁆ = _
    rw [← hZ]
    exact congrArg Subtype.val (hY Z)
  rw [hp] at hu
  obtain ⟨c, hc⟩ := RealGrading.exists_weight_of_mem_iSup
    (c := fun c : {c : ℝ // 0 < c} => (c.val : ℂ)) (fun h => hn (Subtype.ext h)) ha hu
  rw [← hc]
  exact c.property

/-- Construct a compact transfer using a common compact Cartan and a choice
of positive roots in the ambient compact algebra. -/
def compactTransferOfRegular (C : VoganCartan R)
    (hT : ∃ S : LieSubalgebra ℝ Q.levi.group.realKAlgebra,
      S.IsCartanSubalgebra ∧
      Q.levi.group.complexSpan (S.toSubmodule.map Q.levi.group.realKAlgebra.toSubmodule.subtype) =
        T.toSubmodule.map Q.levi.group.kAlgebra.toSubmodule.subtype)
    (hU : U.IsCartanSubalgebra)
    (hC : R.complexSpan C.compactLie ≤ U.toSubmodule.map R.kAlgebra.toSubmodule.subtype)
    (Z : U) (hz : ∀ α : Module.Dual ℂ U, α ≠ 0 → cartanWeightSpace U.toSubmodule α ≠ ⊥ →
      (α Z).im = 0 ∧ (α Z).re ≠ 0)
    (hp : ∀ α : Module.Dual ℂ U, α ≠ 0 → ∀ Y ∈ cartanWeightSpace U.toSubmodule α,
      Y ≠ 0 → (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical → 0 < (α Z).re) :
    VoganCompactTransfer Q C where
  leviCartan := T
  ambientCartan := U
  levi_isCartan := hT
  ambient_isCartan := hU
  identify := e
  identify_eq := he
  containsCompactFactor := hC
  regular := Z
  regular_eval := hz
  leviRegular_eval := regular_of_ambient e he hz
  positiveOnNilradical := hp
  noncompactAd := Q.pairAdjoint_mem_noncompactNilradical
  noncompactBracket := by
    intro H Y hY
    obtain ⟨X, rfl⟩ := e.surjective H
    rw [he]
    exact Q.lie_mem_noncompactNilradical X Y hY

end VoganThetaParabolic
end Langlands.RealReductive
