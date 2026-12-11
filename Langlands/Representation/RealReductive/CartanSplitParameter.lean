import Langlands.Representation.RealReductive.CartanCoverExponential
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # The split parameter attached to a Cartan cover character -/

set_option autoImplicit false

noncomputable section

open Langlands.LinearLieGroup

universe u v w

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : ParabolicPair R}

namespace RealReductiveGroup

/-- Every continuous character of the split component is an exponential in split coordinates. -/
theorem exists_splitCharacterExponent (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ) :
    ∃ ℓ : R.lieSplitComponent →ₗ[ℝ] ℂ, ∀ Z, R.splitCharacterExp χ Z = Complex.exp (ℓ Z) := by
  let e (Z : R.lieSplitComponent) : R.splitComponent := ⟨R.exp Z, R.exp_mem_splitComponent Z.2⟩
  have he : Continuous e := (R.continuous_exp.comp continuous_subtype_val).subtype_mk _
  have he₀ : e 0 = 1 := Subtype.ext (by simp [e])
  have headd (Z Z' : R.lieSplitComponent) : e (Z + Z') = e Z * e Z' :=
    Subtype.ext (R.exp_add_of_commute (R.commute_of_mem_lieSplitComponent Z.2 (Z' : R.lieAlgebra)))
  exact exists_linearMap_exp_of_continuous_map_add
    (f := R.splitCharacterExp χ) (Units.continuous_val.comp (hχ.comp he))
    (by change (χ (e 0) : ℂ) = 1; rw [he₀, map_one, Units.val_one])
    (fun Z Z' => by
      change (χ (e (Z + Z')) : ℂ) = (χ (e Z) : ℂ) * (χ (e Z') : ℂ)
      rw [headd, map_mul, Units.val_mul])

private theorem lieSplitProjection_eq_zero_of_mem_lieZeroGroup (hR : R.IsInnerType)
    {X : R.lieAlgebra} (hX : X ∈ R.lieZeroGroup) : R.lieSplitProjection X = 0 := by
  have h := R.lieZeroGroup.sub_mem hX (R.sub_lieSplitProjection_mem_lieZeroGroup X)
  rw [sub_sub_cancel] at h
  exact Subtype.ext (R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hR
    (R.lieSplitProjection X).2 h)

end RealReductiveGroup

namespace ParabolicPair

open RealReductiveGroup

private def splitPartToLie (P : ParabolicPair R) : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion P.splitPart_le

private def splitPartToCartan
    (hSplit : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.splitPart ↔ X ∈ 𝔥 ∧ X ∈ R.pSpace) :
    P.splitPart →ₗ[ℝ] 𝔥 :=
  (P.splitPartToLie).codRestrict 𝔥.toSubmodule fun Y => ((hSplit (P.splitPartToLie Y)).mp Y.2).1

private def centralSplitToCartan (h𝔥 : R.IsCartanSubalgebra 𝔥) : R.lieSplitComponent →ₗ[ℝ] 𝔥 :=
  R.lieSplitComponent.subtype.codRestrict 𝔥.toSubmodule fun X =>
    R.center_le_cartan h𝔥 ((R.mem_lieSplitComponent.mp X.2).2)

/-- Extend the inducing differential on `𝔞 ∩ ⁰𝔤` by the prescribed character on `A_G`.
The resulting exponent is imaginary on the trace-form complement of `𝔞_G`. -/
theorem exists_cartanSplitParameter (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.splitPart ↔ X ∈ 𝔥 ∧ X ∈ R.pSpace)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : ∀ α ∈ Φ, R.IsCartanRoot 𝔥 α)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : Continuous η) (hUnit : ∀ x, ‖(η x : ℂ)‖ = 1)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ) :
    ∃ ν : P.ComplexDual,
      (∃ lam : 𝔥 →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential 𝔥 Φ η lam ∧
        ∀ (X : 𝔥) (Y : P.splitPart), ((X : R.lieAlgebra) : 𝔸) = (Y : 𝔸) →
          (Y : 𝔸) ∈ R.zeroGroupLieAlgebra → ν Y = lam X) ∧
      (∀ Y : P.splitPart, (∀ X : R.lieSplitComponent, traceForm (Y : 𝔸) (X.val : 𝔸) = 0) →
        (ν Y).re = 0) ∧
      (∀ X : R.lieSplitComponent,
        Complex.exp (ν (P.centralSplitInclusion X)) = R.splitCharacterExp χ X) := by
  obtain ⟨lam, hlam⟩ := exists_isRhoCoverDifferential_of_cartanRoots hR h𝔥 hΦ hη
  obtain ⟨ℓ, hℓ⟩ := exists_splitCharacterExponent χ hχ
  let hInner := connectedRealPointsInnerType 𝔸 G R hR
  let j := P.splitPartToCartan hSplit
  let i := centralSplitToCartan h𝔥.1
  let q := R.lieSplitProjection.comp P.splitPartToLie
  let ν : P.splitPart →ₗ[ℝ] ℂ := lam.comp (j - i.comp q) + ℓ.comp q
  have hj (Y : P.splitPart) : R.cartanInclusion 𝔥 (j Y) = (Y : 𝔸) := rfl
  have hν (Y : P.splitPart) (hY : (Y : 𝔸) ∈ R.zeroGroupLieAlgebra) : ν Y = lam (j Y) := by
    have hq : q Y = 0 := by
      apply lieSplitProjection_eq_zero_of_mem_lieZeroGroup hInner
      exact R.zeroLieAlgebraInclusion_mem_lieZeroGroup ⟨Y, hY⟩
    simp [ν, hq]
  refine ⟨ν, ⟨lam, hlam, ?_⟩, ?_, ?_⟩
  · intro X Y hXY hY
    change ν Y = lam X
    rw [hν Y hY]
    exact congrArg lam (R.cartanInclusion_injective 𝔥 ((hj Y).trans hXY.symm))
  · intro Y hY
    have hY₀ : P.splitPartToLie Y ∈ R.lieZeroGroup := by
      apply R.orthogonal_lieSplitComponent_le_lieZeroGroup
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro X hX
      have hXd := R.mem_pSpace.mp ((R.mem_lieSplitComponent.mp hX).1)
      have hYd := P.dagger_eq Y Y.property
      rw [R.lieTraceBilinForm_apply, involutionTraceForm_apply, hXd]
      change regularTrace 𝔸 ((X : 𝔸) * (Y : 𝔸)) + regularTrace 𝔸 (R.dagger (Y : 𝔸) * (X : 𝔸)) = 0
      rw [hYd]
      change traceForm (X : 𝔸) (Y : 𝔸) + traceForm (Y : 𝔸) (X : 𝔸) = 0
      rw [traceForm_comm (X : 𝔸), hY ⟨X, hX⟩, add_zero]
    rw [← R.range_zeroLieAlgebraInclusion] at hY₀
    obtain ⟨Z, hZ⟩ := hY₀
    have hZY : (Z : 𝔸) = (Y : 𝔸) := congrArg Subtype.val hZ
    have hYm : (Y : 𝔸) ∈ R.zeroGroupLieAlgebra := hZY ▸ Z.property
    let Y₀ : R.cartanZeroLieAlgebra 𝔥 := ⟨Y, ⟨⟨j Y, hj Y⟩, hYm⟩⟩
    have hYj : R.cartanZeroToCartan 𝔥 Y₀ = j Y :=
      R.cartanInclusion_injective 𝔥 ((cartanInclusion_cartanZeroToCartan Y₀).trans (hj Y).symm)
    change (ν Y).re = 0
    rw [hν Y hYm, ← hYj]
    exact re_eq_zero_of_isRhoCoverDifferential hR h𝔥 hΦ hUnit hlam Y₀
  · intro X
    have hq : q (P.centralSplitInclusion X) = X :=
      Submodule.projectionOnto_apply_left R.isCompl_lieSplitComponent_orthogonal X
    have hj' : j (P.centralSplitInclusion X) = i X := Subtype.ext (Subtype.ext rfl)
    change Complex.exp (ν (P.centralSplitInclusion X)) = _
    rw [hℓ X]
    simp [ν, hq, hj']

/-- The central part of the exponent gives the required split scalar action on induction. -/
theorem hasSplitCharacter_normalizedInduction_of_exponent (hR : R.IsInnerType)
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (χ : R.splitComponent →* ℂˣ)
    (hν : ∀ X : R.lieSplitComponent,
      Complex.exp (ν (P.centralSplitInclusion X)) = R.splitCharacterExp χ X) :
    HasSplitCharacter R (P.normalizedInduction δ ν) χ := by
  intro a x
  obtain ⟨X, hX, h⟩ := R.mem_splitComponent.mp a.property
  let Z : R.lieSplitComponent := ⟨X, hX⟩
  have ha : a = (⟨R.exp Z, R.exp_mem_splitComponent Z.2⟩ : R.splitComponent) := Subtype.ext h.symm
  rw [ha]
  have hact := P.normalizedInductionRep_exp_lieSplitComponent δ ν hR Z
    (show P.normalizedInductionSpace δ ν from x)
  rw [hν Z] at hact
  exact hact

end ParabolicPair

end Langlands.RealReductive
