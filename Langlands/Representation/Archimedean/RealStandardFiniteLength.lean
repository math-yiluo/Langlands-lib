import Langlands.Algebra.EnvelopingNoetherian
import Langlands.Representation.Archimedean.RealStandardFiniteGeneration
import Langlands.Representation.Archimedean.RealStandardRelativeAnnihilator
import Langlands.Representation.Archimedean.RealBlockPositionData
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Chain conditions of real standard Harish-Chandra modules -/

noncomputable section

open Langlands.LocalFactor.Archimedean MeasureTheory
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealStandardFiniteLength

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealPrincipalSeriesDuality.measurableSpaceK

open RealPrincipalSeriesDuality RealLeviDuality RealJacquetFiniteGeneration PartialJacquet

variable {n : ℕ} {ds : List RealBlock}

local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "𝔤" => ℂ ⊗[ℝ] M
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation:max "χ" ds:max => realPositionCharacter ds
local notation:max "V" ds:max => (StdSpace n ds : Type)
local notation:max "D" ds:max => (DualSpace n ds : Type)
local notation:max "π" ds:max => realStandardLie n ds
local notation:max "ρ" ds:max => realStandardRep n ds
local notation:max "πᵈ" ds:max => principalSeriesLie ℝ n (dualChar (χ ds))
local notation:max "ρᵈ" ds:max => principalSeriesRep ℝ n (dualChar (χ ds))

/-- The subspaces of a real standard module stable under both actions. -/
abbrev StableSubspaces (n : ℕ) (ds : List RealBlock) :=
  {W : Submodule ℂ (StdSpace n ds) // IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W}

private abbrev DualSubspaces (n : ℕ) (ds : List RealBlock) :=
  {W : Submodule ℂ (DualSpace n ds) // IsGKSubmodule
    (principalSeriesRep ℝ n (dualChar (realPositionCharacter ds)))
    (principalSeriesLie ℝ n (dualChar (realPositionCharacter ds))) W}

private theorem wellFoundedGT_stableSubspaces (hd : realRank ds = n) :
    WellFoundedGT (StableSubspaces n ds) := by
  classical
  let b := Module.finBasis ℝ M
  let _ : FiniteDimensional ℂ 𝔤 := Module.Finite.of_basis (b.baseChange ℂ)
  let _ : IsNoetherianRing U :=
    Langlands.Algebra.UniversalEnveloping.envelopingNoetherian ℂ 𝔤
  let A := envelopingAction (π ds)
  let _ : Module U (V ds) := Module.compHom (V ds) A.toRingHom
  have hc (c : ℂ) (v : V ds) : (algebraMap ℂ U c) • v = c • v := by
    change A (algebraMap ℂ U c) v = c • v
    rw [A.commutes]
    rfl
  have hX (X : 𝔤) (v : V ds) : UniversalEnvelopingAlgebra.ι ℂ X • v = π ds X v := by
    change A (UniversalEnvelopingAlgebra.ι ℂ X) v = _
    rw [show A (UniversalEnvelopingAlgebra.ι ℂ X) = π ds X from JacquetCenter.envelopingAction_ι _ _]
  obtain ⟨F, hFdim, hF⟩ := realStandardFiniteGeneration n ds hd
  obtain ⟨m, B, hB⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((Submodule.fg_iff_finiteDimensional F).mpr hFdim)
  let S := Submodule.span U (Set.range B)
  let T : Submodule ℂ (V ds) := {
    carrier := S
    zero_mem' := S.zero_mem
    add_mem' := S.add_mem
    smul_mem' c v hv := hc c v ▸ S.smul_mem (algebraMap ℂ U c) hv }
  have hFT : F ≤ T := by
    rw [← hB, Submodule.span_le]
    exact fun _ h => Submodule.subset_span h
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← hF]
    apply wordSpan_le
    intro w v hv
    induction w with
    | nil => simpa using hFT hv
    | cons X w ih =>
      rw [wordOp_cons, Module.End.mul_apply, op, ← hX]
      exact S.smul_mem _ ih
  have hS : S = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    change v ∈ T
    rw [hT]
    exact Submodule.mem_top
  let _ : Module.Finite U (V ds) := Module.Finite.of_fg_top
    ((Submodule.fg_iff_exists_fin_generating_family).mpr ⟨m, B, hS⟩)
  let Q (W : StableSubspaces n ds) : Submodule U (V ds) := {
    carrier := W.val
    zero_mem' := W.val.zero_mem
    add_mem' := W.val.add_mem
    smul_mem' := by
      have h (a : U) : ∀ v ∈ W.val, a • v ∈ W.val := by
        induction a using InfinitesimalCharacter.envInduction with
        | algebraMap c =>
          intro v hv
          rw [hc]
          exact W.val.smul_mem _ hv
        | ι X =>
          intro v hv
          rw [hX]
          exact W.prop.2 X v hv
        | mul a b ha hb =>
          intro v hv
          rw [mul_smul]
          exact ha _ (hb _ hv)
        | add a b ha hb =>
          intro v hv
          rw [add_smul]
          exact W.val.add_mem (ha _ hv) (hb _ hv)
      exact h }
  refine Subrelation.wf (r := InvImage (· > ·) Q) ?_ (InvImage.wf Q wellFounded_gt)
  intro X Y h
  exact lt_iff_le_not_ge.mpr ⟨h.le, not_le_of_gt h⟩

private def inversePositions (n : ℕ) (ds : List RealBlock) : List RealCharacterData :=
  List.ofFn fun i : Fin n => (RealJacquetFrobenius.charData
    (RealBlockPosition.realPositionSign ds i) (GramFormula.realPositionExponent ds i)).inverse

private theorem scalarInverseSeries (n : ℕ) (ds : List RealBlock) :
    realStandardModule n ((inversePositions n ds).map RealBlock.character) =
      principalSeries ℝ n (dualChar (realPositionCharacter ds)) := by
  have hchars : RealStrictCharacterLanglandsQuotient.IsCharacterList
      ((inversePositions n ds).map RealBlock.character) := by
    intro b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨c, rfl⟩
  rw [RealStrictCharacterLanglandsQuotient.realStandardModule_eq hchars]
  apply RealBlockPosition.principalSeries_congr
  intro i
  funext x
  rw [RealJacquetFrobenius.realPositionCharacter_map_character _ i (by simp [inversePositions])]
  dsimp only [inversePositions]
  rw [List.getElem_ofFn]
  change (((RealJacquetFrobenius.charData (RealBlockPosition.realPositionSign ds i)
    (GramFormula.realPositionExponent ds i)).character x)⁻¹ : ℂˣ).val =
    (realPositionCharacter ds i x)⁻¹
  rw [Units.val_inv_eq_inv_val, RealJacquetFrobenius.charData_character_apply,
    RealBlockPosition.realPositionCharacter_eq_charFun]

private theorem wellFoundedGT_dualSubspaces : WellFoundedGT (DualSubspaces n ds) := by
  let es := (inversePositions n ds).map RealBlock.character
  have hes : realRank es = n := by
    rw [show realRank es = (inversePositions n ds).length from realRank_map_character _]
    simp [inversePositions]
  have hcarrier : StdSpace n es = DualSpace n ds :=
    congrArg (fun S => kFiniteFunctions S (unitaryCompact ℝ n)) (scalarInverseSeries n ds)
  let e : V es ≃ₗ[ℂ] D ds := LinearEquiv.ofEq _ _ hcarrier
  have hk (k : K) (v : V es) : e (ρ es k v) = ρᵈ ds k (e v) := rfl
  have hπ (X : 𝔤) (v : V es) : e (π es X v) = πᵈ ds X (e v) := by
    induction X using TensorProduct.inductionOn with
    | tmul c Y =>
      apply Subtype.ext
      change (π es (c ⊗ₜ Y) v).val = (πᵈ ds (c ⊗ₜ Y) (e v)).val
      have ht : (c ⊗ₜ[ℝ] Y) = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [coe_principalSeriesLie_tmul, ht, map_smul, LinearMap.smul_apply,
        Submodule.coe_smul, realStandardLie_one_tmul_apply_coe]
      rfl
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  let Q (W : DualSubspaces n ds) : StableSubspaces n es :=
    ⟨W.val.comap e.toLinearMap, ⟨fun k v hv => by
      change e (ρ es k v) ∈ W.val
      rw [hk]
      exact W.prop.1 k _ hv, fun X v hv => by
      change e (π es X v) ∈ W.val
      rw [hπ]
      exact W.prop.2 X _ hv⟩⟩
  refine Subrelation.wf (r := InvImage (· > ·) Q) ?_
    (InvImage.wf Q (wellFoundedGT_stableSubspaces hes))
  intro X Y h
  exact (Submodule.comap_lt_comap_iff_of_surjective e.surjective).mpr h

private def ann (W : Submodule ℂ (StdSpace n ds)) : Submodule ℂ (DualSpace n ds) :=
  annihilator n ds (W.map (StdSpace n ds).subtype) (by
    rintro _ ⟨v, _, rfl⟩
    exact continuous_of_mem_stdSpace v.prop)

private theorem mem_ann_iff {W : Submodule ℂ (StdSpace n ds)} {u : D ds} :
    u ∈ ann W ↔ ∀ v ∈ W, ∫ k : unitaryCompact ℝ n, u.val k * v.val k ∂haarK n = 0 := by
  constructor
  · intro hu v hv
    exact hu _ ⟨v, hv, rfl⟩
  · rintro hu _ ⟨v, hv, rfl⟩
    exact hu _ hv

private theorem ann_stable (W : StableSubspaces n ds) :
    IsGKSubmodule (ρᵈ ds) (πᵈ ds) (ann W.val) := by
  refine ⟨?_, ?_⟩
  · intro k u hu
    rw [mem_ann_iff] at hu ⊢
    intro v hv
    rw [principalSeriesRep_apply_coe, integral_rightTranslation_mul _ _ k.prop]
    exact hu (ρ ds k⁻¹ v) (W.prop.1 _ _ hv)
  · intro X u hu
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      rw [mem_ann_iff] at hu ⊢
      intro v hv
      rw [coe_principalSeriesLie_tmul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, integral_rightDerivative_mul
        (RealStrictCharacterLanglandsQuotient.isSignedPower ds) u.prop.1 v.prop.1.1 X]
      have h := hu (π ds (1 ⊗ₜ X) v) (W.prop.2 _ v hv)
      rw [realStandardLie_one_tmul_apply_coe] at h
      rw [h, neg_zero, mul_zero]
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact (ann W.val).add_mem hX hY

private theorem wellFoundedLT_stableSubspaces : WellFoundedLT (StableSubspaces n ds) := by
  let A (W : StableSubspaces n ds) : DualSubspaces n ds := ⟨ann W.val, ann_stable W⟩
  refine Subrelation.wf (r := InvImage (· > ·) A) ?_
    (InvImage.wf A wellFoundedGT_dualSubspaces)
  intro W N h
  change (ann N.val : Submodule ℂ (DualSpace n ds)) < ann W.val
  have hle : W.val ≤ N.val := h.le
  refine lt_iff_le_not_ge.mpr ⟨fun u hu => mem_ann_iff.mpr
    (fun v hv => mem_ann_iff.mp hu _ (hle hv)), ?_⟩
  intro h'
  obtain ⟨v, hvN, hvW⟩ := IsConcreteLE.exists_of_lt (show W.val < N.val from h)
  obtain ⟨u, hu, hv⟩ := realStandardRelativeAnnihilator n ds W.val W.prop.1 v hvW
  exact hv (mem_ann_iff.mp (h' (mem_ann_iff.mpr hu)) v hvN)

/-- At its stipulated rank every real standard module satisfies both chain
conditions for compact- and Lie-stable subspaces. -/
def RealStandardFiniteLengthStatement : Prop :=
  ∀ (n : ℕ) (ds : List RealBlock), realRank ds = n →
    WellFoundedLT (StableSubspaces n ds) ∧ WellFoundedGT (StableSubspaces n ds)

theorem realStandardFiniteLength : RealStandardFiniteLengthStatement :=
  fun _ _ hd => ⟨wellFoundedLT_stableSubspaces, wellFoundedGT_stableSubspaces hd⟩

end Langlands.Archimedean.RealStandardFiniteLength
