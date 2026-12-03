import Langlands.Correspondence.Laumon.FourierFiniteCycleRankReduction
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof

/-!
# Vanishing at source infinity on the finite Fourier chart at zero

The finite-cycle rank formula at the target origin gives the vanishing of the degree `−1`
stalk at source infinity when the signed rank and Swan conductor on `[0, 1)` are both zero.
For a shifted extension by zero of a lisse sheaf this follows from disjointness of the slope
support at infinity and `[0, 1)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The degree `−1` stalk at the source infinity on the finite chart over the target origin. -/
abbrev finiteFourierOriginChartStalk (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  pointStalkCohomology Λ
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k 0))
    (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
    (finiteFourierInfinityStrictPoint k (0 : k)) (-1)

omit [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem isZero_of_padicCoefficient_finrank_eq_zero
    {M : ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ))}
    (hFinite : Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) M)
    (hRank : Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) M = 0) :
    IsZero M := by
  let R := MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)
  let : Nontrivial R := by
    refine ⟨0, 1, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ ?_⟩
    have h' := congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h
    simpa only [map_zero, map_one] using h'.symm
  let e : PadicAlgCl ℓ ≃+* R := RingEquiv.ofBijective (Profinite.PadicAlgCl.constRingHom ℓ)
    ⟨(Profinite.PadicAlgCl.constRingHom ℓ).injective,
      Profinite.PadicAlgCl.constRingHom_surjective ℓ⟩
  let : Field R := (e.symm.isField (Field.toIsField _)).toField
  let : Module.Finite R M := hFinite
  exact ModuleCat.isZero_iff_subsingleton.mpr ((Module.finrank_eq_zero_iff_of_free R M).mp hRank)

/-- Laumon's finite-cycle rank formula implies vanishing of the stalk at `(∞,0')` when the two
signed slope invariants on `[0,1)` vanish. -/
theorem isZero_finiteFourierOriginChartStalk (hRank : FourierFiniteCycleRankStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hSlopeRank : infinitySlopeRank k ℓ K (Set.Ico 0 1) = 0)
    (hSlopeSwan : infinitySlopeSwan k ℓ K (Set.Ico 0 1) = 0) :
    IsZero (finiteFourierOriginChartStalk ℓ ψ K) := by
  let z : (fourierLine k).left.finitePoints := ⟨fourierPoint k 0, fourierPoint_mem_finitePoints k 0⟩
  obtain ⟨_, hFinite, hDim, _, _, hZero⟩ :=
    hRank k ℓ ψ hψ K hK k 0 z (fourierBaseChangePoint_zero k k).symm
  have h := hZero rfl
  rw [hSlopeRank, hSlopeSwan, Int.cast_zero, neg_zero, add_zero] at h
  exact isZero_of_padicCoefficient_finrank_eq_zero ℓ hFinite (hDim.trans (Nat.cast_eq_zero.mp h))

/-- The finite origin chart stalk of `j_!F[1]` vanishes if the completed monodromy of `F` at
infinity has no slopes in `[0,1)`. -/
theorem isZero_finiteFourierOriginChartStalk_zeroExtendedShift
    (hRank : FourierFiniteCycleRankStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (h : Disjoint (slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F)) (Set.Ico 0 1)) :
    IsZero (finiteFourierOriginChartStalk ℓ ψ (zeroExtendedShift k ℓ F)) := by
  have hSummand (μ : ℝ) (hμ : μ ∈ Set.Ico (0 : ℝ) 1) :
      slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ := by
    by_contra hb
    exact Set.disjoint_left.mp h hb hμ
  refine isZero_finiteFourierOriginChartStalk ℓ hRank ψ hψ _
    (isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse F) ?_ ?_
  · rw [infinitySlopeRank_zeroExtendedShift k ℓ zeroExtensionPullback,
      finsum_mem_finrank_slopeSummand_eq_zero k ℓ _ _ hSummand, neg_zero]
  · rw [infinitySlopeSwan_zeroExtendedShift k ℓ zeroExtensionPullback,
      finsum_mem_slope_mul_finrank_eq_zero k ℓ _ _ hSummand, neg_zero]

end Langlands.Henniart.Laumon
