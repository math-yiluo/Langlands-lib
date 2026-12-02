import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks
import Langlands.Correspondence.Laumon.FourierBaseChangePoints
import Langlands.Correspondence.Laumon.DerivedModuleEuler
import Langlands.Correspondence.Laumon.LocalTermsBounds

/-!
# Reduction of the ranks of vanishing cycles at a finite Fourier target

The specialization triangle computes the rank in degree `-1` as the difference between the
signed stalk and generic ranks, given the two stalk comparisons and concentration in that degree.
Laumon (1987), Proposition (2.3.1.1), expresses this difference by the two slope formulas of
Corollaire (2.3.2.3).
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The origin over an extension field projects to the origin. -/
theorem fourierBaseChangePoint_zero (k κ : Type u) [Field k] [Field κ] [Algebra k κ] :
    fourierBaseChangePoint k κ 0 = fourierPoint k 0 := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  have zeroSection (F : Type u) [Field F] :
      rationalPointHom F 0 = AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of F)) := by
    rw [rationalPointHom, AffineSpace.zeroSection, map_zero]
    rfl
  have h : rationalPointHom κ 0 ≫ fourierLineBaseChange k κ = f ≫ rationalPointHom k 0 := by
    change rationalPointHom κ 0 ≫ AffineSpace.map PUnit.{u + 1} f = f ≫ rationalPointHom k 0
    simpa only [← zeroSection] using AffineSpace.zeroSection_comp_map (n := PUnit.{u + 1}) f
  change (rationalPointHom κ 0 ≫ fourierLineBaseChange k κ).base _ = _
  rw [h]
  exact congrArg (rationalPointHom k 0).base (Subsingleton.elim _ _)

section NumericalRank

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 12000 in
/-- The long exact sequence at the geometric special point gives finiteness of the vanishing
stalk cohomology and computes its rank in degree `-1` when it is concentrated there. -/
theorem finiteTargetVanishingStalk_rank (hSpecial : FiniteTargetSpecialStalkStatement.{u})
    (hNearby : FiniteTargetNearbyStalkStatement.{u})
    (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    {κ : Type u} [Field κ] [Fintype κ] [Algebra k κ] (a : κ)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k κ a)
    (hConcentrated : ∀ n : ℤ, n ≠ -1 →
      IsZero (pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
        (vanishingCycles Λ (ι := endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
          (finiteTargetTraitComplex ℓ a M))
        (finiteFourierTargetPoint κ) n)) :
    let V := pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
      (vanishingCycles Λ (ι := endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
        (finiteTargetTraitComplex ℓ a M))
      (finiteFourierTargetPoint κ) (-1)
    Module.Finite (MonObj.Γ Λ) V ∧
      (Module.finrank (MonObj.Γ Λ) V : ℤ) =
        stalkRank k ℓ (fourierLine k) M z - genericRank ℓ (fourierLine k).left M := by
  let R := MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)
  let : Nontrivial R := by
    refine ⟨0, 1, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ ?_⟩
    have h' := congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h
    simpa only [map_zero, map_one] using h'.symm
  let : Field R := by
    let e : PadicAlgCl ℓ ≃+* R :=
      RingEquiv.ofBijective (Profinite.PadicAlgCl.constRingHom ℓ)
        ⟨(Profinite.PadicAlgCl.constRingHom ℓ).injective,
          Profinite.PadicAlgCl.constRingHom_surjective ℓ⟩
    exact (e.symm.isField (Field.toIsField _)).toField
  let f := 𝟙 (Spec (.of (endRing κ)))
  let B := strictChartPullback Λ (endStrictRingHom κ) f (finiteTargetTraitComplex ℓ a M)
  let S := chartVanishingTriangle Λ f B
  let T := pointStalkCoefficientTriangle Λ (finiteFourierTargetPoint κ) S
  have hT : T ∈ distTriang _ :=
    pointStalkCoefficientTriangle_distinguished Λ (finiteFourierTargetPoint κ) S
      (chosenCoconeTriangle_distinguished (chartSpecialization Λ f B))
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} R)
  have h₁ (n : ℤ) : Module.Finite R ((H n).obj T.obj₁) :=
    (hSpecial k ℓ M κ a z hz n).1
  have h₂ (n : ℤ) : Module.Finite R ((H n).obj T.obj₂) :=
    (hNearby k ℓ M κ a n).1
  have h₃ (n : ℤ) (hn : n ≠ -1) : IsZero ((H n).obj T.obj₃) := hConcentrated n hn
  change Module.Finite R ((H (-1)).obj T.obj₃) ∧
    (Module.finrank R ((H (-1)).obj T.obj₃) : ℤ) =
      stalkRank k ℓ (fourierLine k) M z - genericRank ℓ (fourierLine k).left M
  refine ⟨DerivedCategory.finite_homology_obj₃_of_distTriang T hT h₁ h₂ (-1), ?_⟩
  have hDim₁ (n : ℤ) : Module.finrank R ((H n).obj T.obj₁) =
      stalkDimension k ℓ (fourierLine k) M n z := (hSpecial k ℓ M κ a z hz n).2
  have hDim₂ (n : ℤ) : Module.finrank R ((H n).obj T.obj₂) =
      Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ (fourierLine k).left (curveCohomologySheaf ℓ (fourierLine k).left M n)) :=
    (hNearby k ℓ M κ a n).2
  have s₂ : (Function.support fun n : ℤ ↦ Module.finrank R ((H n).obj T.obj₂)).Finite := by
    simp only [hDim₂]
    exact finite_support_finrank_genericStalk ℓ (fourierLine k).left M
  have s₃ : (Function.support fun n : ℤ ↦ Module.finrank R ((H n).obj T.obj₃)).Finite := by
    refine (Set.finite_singleton (-1)).subset fun n hn ↦ ?_
    by_contra hne
    have : Subsingleton ((H n).obj T.obj₃) := ModuleCat.subsingleton_of_isZero (h₃ n hne)
    exact hn Module.finrank_zero_of_subsingleton
  have hEuler := DerivedCategory.moduleEulerCharacteristic_of_distTriang T hT h₁ h₂ s₂ s₃
  have e₁ : DerivedCategory.moduleEulerCharacteristic T.obj₁ =
      stalkRank k ℓ (fourierLine k) M z := by
    unfold DerivedCategory.moduleEulerCharacteristic stalkRank
    exact finsum_congr fun n ↦ by rw [hDim₁ n]
  have e₂ : DerivedCategory.moduleEulerCharacteristic T.obj₂ =
      genericRank ℓ (fourierLine k).left M := by
    unfold DerivedCategory.moduleEulerCharacteristic genericRank
    exact finsum_congr fun n ↦ by rw [hDim₂ n]
  rw [e₁, e₂, DerivedCategory.moduleEulerCharacteristic_of_concentrated T.obj₃ (-1) h₃]
    at hEuler
  norm_num [Int.negOnePow_neg] at hEuler
  let r : ℤ := Module.finrank R ((H (-1)).obj T.obj₃)
  change genericRank ℓ (fourierLine k).left M =
    stalkRank k ℓ (fourierLine k) M z + -r at hEuler
  change r = stalkRank k ℓ (fourierLine k) M z - genericRank ℓ (fourierLine k).left M
  omega

set_option maxHeartbeats 600000 in
/-- Express the signed stalk rank minus the signed generic rank of the Fourier transform
by the two slope formulas of `FourierLocalRankStatement`. -/
theorem fourierRankDifference_slopeFormulas (hRank : FourierLocalRankStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    {κ : Type u} [Field κ] [Fintype κ] [Algebra k κ] [Fact (ringChar κ ≠ ℓ)] (a : κ)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k κ a) :
    let K' := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
    let r := stalkRank k ℓ (fourierLine k) K' z - genericRank ℓ (fourierLine k).left K'
    (a ≠ 0 → (r : ℝ) = -infinitySlopeRank k ℓ K {1} +
      slopeOneTwistedSwan κ ℓ (fourierBaseChange k ℓ κ K) (traceCharacter k ψ κ) a) ∧
    (a = 0 → (r : ℝ) = -infinitySlopeRank k ℓ K (Set.Ico 0 1) +
      infinitySlopeSwan k ℓ K (Set.Ico 0 1)) := by
  dsimp only
  rw [Int.cast_sub]
  obtain ⟨_, _, hNonzero, hZero, _⟩ := hRank k ℓ ψ hψ K hK
  constructor
  · intro ha
    rw [hNonzero κ a z ha hz]
    abel
  · intro ha
    have hz0 : z.1 = fourierPoint k 0 := by rw [hz, ha, fourierBaseChangePoint_zero]
    rw [hZero z hz0]
    abel

end NumericalRank

/-- The reduction of the finite-target vanishing-cycle rank formulas to the isomorphism and
degree concentration of vanishing cycles, the local rank formulas for the Fourier transform,
and the two stalk comparisons for specialization. -/
def FourierFiniteCycleRankReductionStatement : Prop :=
  FourierFiniteVanishingCyclesStatement.{u} →
    FourierLocalRankStatement.{u} →
    FiniteTargetSpecialStalkStatement.{u} →
    FiniteTargetNearbyStalkStatement.{u} →
    FourierFiniteCycleRankStatement.{u}

private theorem finite_rank_of_moduleIso {R : Type*} [Ring R] {X Y : ModuleCat R}
    (e : X ≅ Y) (hX : Module.Finite R X) :
    Module.Finite R Y ∧ Module.finrank R Y = Module.finrank R X :=
  ⟨Module.Finite.equiv e.toLinearEquiv, e.toLinearEquiv.finrank_eq.symm⟩

set_option maxHeartbeats 1000000 in
/-- Laumon's finite-target rank formulas from the stalk comparisons and local rank formulas. -/
theorem fourierFiniteCycleRankReduction : FourierFiniteCycleRankReductionStatement.{u} := by
  intro hV hRank hSpecial hNearby k _ _ ℓ _ _ ψ hψ K hK κ _ _ _ _ a z hz
  obtain ⟨hConcentrated, S, T, _, _, t, hComparison⟩ := hV k ℓ ψ κ a
  let M := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
  obtain ⟨hFinite, hDiff⟩ :=
    finiteTargetVanishingStalk_rank ℓ hSpecial hNearby M a z hz (hConcentrated K hK).2
  have hIso := (hComparison K).2.2.1
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let F := R((toSpecZ (Spec (.of (strictResidueRing κ))))_*⟦Λ⟧) ⋙
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor ⋙
    DerivedCategory.homologyFunctor _ (-1)
  let e := F.mapIso (asIso (finiteFourierStalkRestriction ℓ T ψ a K (t K)))
  obtain ⟨hChartFinite, hRankEq⟩ := @finite_rank_of_moduleIso _ _ _ _ e hFinite
  refine ⟨hFinite, hChartFinite, hRankEq, hDiff, ?_, ?_⟩
  · intro ha
    have d := (fourierRankDifference_slopeFormulas ℓ hRank ψ hψ K hK a z hz).1 ha
    simpa only [Int.cast_natCast] using (congrArg (fun n : ℤ ↦ (n : ℝ)) hDiff).trans d
  · intro ha
    have d := (fourierRankDifference_slopeFormulas ℓ hRank ψ hψ K hK a z hz).2 ha
    simpa only [Int.cast_natCast] using (congrArg (fun n : ℤ ↦ (n : ℝ)) hDiff).trans d

end Langlands.Henniart.Laumon
