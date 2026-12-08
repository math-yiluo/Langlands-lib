import Langlands.Representation.RealReductive.SplitComponentIntegralWeights
import Langlands.Representation.RealReductive.SplitComponentZeroGroup

/-! # The split-component product and the hull of the zero group -/

set_option autoImplicit false

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

private theorem expAd_apply_of_ad_apply_eq_zero {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (Y z : L) (hz : LieAlgebra.ad ℂ L Y z = 0) :
    expAd L Y z = z := by
  let E := Module.End ℂ L
  let b := Module.finBasis ℂ E
  let : NormedRing (Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ) :=
    Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  let N := NormedRing.induced E _ (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)
  let NA : @NormedAlgebra ℂ E _ N.toSeminormedRing := by
    letI := N
    exact { (inferInstance : Algebra ℂ E) with
      norm_smul_le := fun r x => by
        show ‖Algebra.leftMulMatrix b (r • x)‖ ≤ ‖r‖ * ‖Algebra.leftMulMatrix b x‖
        rw [map_smul]
        exact norm_smul_le r _ }
  have hτ : moduleTopology ℂ E = N.toUniformSpace.toTopologicalSpace := by
    let := N
    let := NA
    have := isModuleTopologyOfFiniteDimensional (𝕜 := ℂ) (E := E)
    exact (eq_moduleTopology ℂ E).symm
  let : NormedRing E :=
    { N with toMetricSpace := @MetricSpace.replaceTopology E (moduleTopology ℂ E) N.toMetricSpace hτ }
  let : NormedAlgebra ℂ E := { (inferInstance : Algebra ℂ E) with
    norm_smul_le := NA.norm_smul_le }
  have : IsModuleTopology ℂ E := ⟨rfl⟩
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let c := (Module.finBasis ℂ L).equivFun
  let F : E →ₗ[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    c.toLinearMap.comp (LinearMap.applyₗ (R := ℂ) z)
  let F' : E →L[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    ⟨F, IsModuleTopology.continuous_of_linearMap F⟩
  let D : E := LieAlgebra.ad ℂ L Y
  apply c.injective
  change F' (NormedSpace.exp D) = c z
  rw [NormedSpace.exp_eq_tsum ℂ, F'.map_tsum (NormedSpace.expSeries_summable' D)]
  rw [tsum_eq_single 0]
  · simp [F', F, E]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hpow : (D ^ (k + 1)) z = 0 := by
      rw [pow_succ, Module.End.mul_apply, show D z = 0 from hz, map_zero]
    rw [map_smul, show F' (D ^ (k + 1)) = c ((D ^ (k + 1)) z) from rfl, hpow,
      map_zero, smul_zero]

section Product

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private def splitInclusion : R.lieSplitComponent →ₗ[ℝ] 𝔸 :=
  R.lieAlgebra.toSubmodule.subtype.comp R.lieSplitComponent.subtype

private theorem splitBasisFamily_dagger {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (i : Fin d) : R.dagger (R.splitBasisFamily b i) = R.splitBasisFamily b i :=
  (R.mem_lieSplitComponent_iff_commute.mp (b i).property).1

private theorem splitBasisFamily_commute {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (i j : Fin d) : Commute (R.splitBasisFamily b i) (R.splitBasisFamily b j) :=
  R.commute_of_mem_lieSplitComponent (b i).property (b j).val

private theorem commute_of_innerType (h : R.IsInnerType) (g : G) (X : R.lieSplitComponent) :
    Commute (R.toUnits g : 𝔸) (X.val : 𝔸) := by
  let z : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] X.val
  have hz (Y : R.complexLieAlgebra) : LieAlgebra.ad ℂ R.complexLieAlgebra Y z = 0 := by
    change ⁅Y, z⁆ = 0
    induction Y using TensorProduct.inductionOn with
    | tmul a Y =>
      have hY := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X.val).mp
        X.property.2 Y
      simp [z, LieAlgebra.ExtendScalars.bracket_tmul, hY]
    | add Y W hY hW => rw [add_lie, hY, hW, add_zero]
  let E := Module.End ℂ R.complexLieAlgebra
  let S : Subgroup Eˣ :=
    { carrier := {a | (a : E) z = z}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change (a : E) z = z at ha
        change (b : E) z = z at hb
        change ((a * b : Eˣ) : E) z = z
        rw [Units.val_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change (a : E) z = z at ha
        change ((a⁻¹ : Eˣ) : E) z = z
        calc
          ((a⁻¹ : Eˣ) : E) z = ((a⁻¹ : Eˣ) : E) ((a : E) z) := congrArg _ ha.symm
          _ = z := by rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl }
  have hS : innerAutomorphismGroup R.complexLieAlgebra ≤ S := (Subgroup.closure_le S).mpr <| by
    rintro a ⟨Y, hY⟩
    change (a : E) z = z
    rw [hY]
    exact expAd_apply_of_ad_apply_eq_zero Y z (hz Y)
  have had : R.complexAdjoint g z = z := hS (h g)
  change R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] X.val) = (1 : ℂ) ⊗ₜ[ℝ] X.val at had
  rw [R.complexAdjoint_tmul] at had
  let p : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
    (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp
      (TensorProduct.map Complex.reCLM.toLinearMap LinearMap.id)
  have hp (Y : R.lieAlgebra) : p ((1 : ℂ) ⊗ₜ[ℝ] Y) = Y := by
    simp [p]
  have hadj : R.adjoint g X.val = X.val := by
    simpa only [hp] using congrArg p had
  have hc := congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) hadj
  rw [R.coe_adjoint_apply] at hc
  show (R.toUnits g : 𝔸) * (X.val : 𝔸) = (X.val : 𝔸) * (R.toUnits g : 𝔸)
  calc
    _ = (R.toUnits g * (X.val : 𝔸) * ((R.toUnits g)⁻¹ : 𝔸ˣ)) * R.toUnits g := by
      rw [mul_assoc ((R.toUnits g : 𝔸) * (X.val : 𝔸)), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]
    _ = _ := congrArg (· * (R.toUnits g : 𝔸)) hc

private theorem splitComponent_le_center_of_innerType (h : R.IsInnerType) :
    R.splitComponent ≤ Subgroup.center G := by
  let := moduleNormedRing 𝔸
  intro a ha
  obtain ⟨X, hX, rfl⟩ := R.mem_splitComponent.mp ha
  refine Subgroup.mem_center_iff.mpr fun g => R.toUnits_injective (Units.ext ?_)
  simp only [map_mul, Units.val_mul, R.coe_toUnits_exp]
  exact (commute_of_innerType R h g ⟨X, hX⟩).exp_right.eq

private theorem mem_span_splitBasisFamily {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    {Y : R.lieAlgebra} (hY : Y ∈ R.lieSplitComponent) :
    (Y : 𝔸) ∈ Submodule.span ℝ (Set.range (R.splitBasisFamily b)) := by
  have h := Submodule.mem_map_of_mem (f := splitInclusion R) (b.mem_span ⟨Y, hY⟩)
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

private def traceCoordinates {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) :
    R.lieSplitComponent ≃ₗ[ℝ] (Fin d → ℝ) := by
  let F : R.lieSplitComponent →ₗ[ℝ] (Fin d → ℝ) := LinearMap.pi fun i =>
    (regularTrace 𝔸).comp ((LinearMap.mulLeft ℝ (R.splitBasisFamily b i)).comp (splitInclusion R))
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro Y hY
    let L := (regularTrace 𝔸).comp ((LinearMap.mulRight ℝ (splitInclusion R Y)).comp (splitInclusion R))
    have hL : L = 0 := by
      apply b.ext
      intro i
      exact congrFun hY i
    have hz : regularTrace 𝔸 (splitInclusion R Y * splitInclusion R Y) = 0 :=
      LinearMap.congr_fun hL Y
    by_contra hn
    have hn' : splitInclusion R Y ≠ 0 := fun h => hn (Subtype.ext (Subtype.ext h))
    have h := R.dagger_isPositive (splitInclusion R Y) hn'
    have hd : R.dagger (splitInclusion R Y) = splitInclusion R Y :=
      (R.mem_lieSplitComponent_iff_commute.mp Y.property).1
    rw [hd, ← regularTrace_apply, hz] at h
    exact (lt_irrefl _ h)
  have hdim : Module.finrank ℝ R.lieSplitComponent = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  exact LinearEquiv.ofBijective F
    ⟨hF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hF⟩

private theorem traceCoordinates_apply {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (Y : R.lieSplitComponent) (i : Fin d) :
    traceCoordinates R b Y i = regularTrace 𝔸 (R.splitBasisFamily b i * splitInclusion R Y) :=
  rfl

private theorem exists_splitProductEquiv {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (hb : R.IsIntegralWeightBasis b) (hcentral : R.splitComponent ≤ Subgroup.center G)
    (hcomm : ∀ (g : G) (i : Fin d), Commute (R.toUnits g : 𝔸) (R.splitBasisFamily b i)) :
    ∃ e : (R.zeroGroup × R.splitComponent) ≃ₜ* G,
      ∀ x : R.zeroGroup × R.splitComponent, e x = (x.1 : G) * (x.2 : G) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let F := traceCoordinates R b
  let f (g : G) (i : Fin d) := characterLog (R.splitWeightCharacter b hcomm i) g
  have hf : Continuous f := continuous_pi fun i =>
    continuous_characterLog _ (R.continuous_splitWeightCharacter b hcomm i)
  let A (g : G) := F.symm (f g)
  have hA : Continuous A := (IsModuleTopology.continuous_of_linearMap F.symm.toLinearMap).comp hf
  let a (g : G) : R.splitComponent := ⟨R.exp (A g), R.exp_mem_splitComponent (A g).property⟩
  have ha : Continuous fun g => (a g : G) :=
    R.continuous_exp.comp (continuous_subtype_val.comp hA)
  have hexp (Y : R.lieSplitComponent) : f (R.exp Y) = F Y := by
    funext i
    rw [traceCoordinates_apply]
    exact R.characterLog_splitWeightCharacter_exp b hcomm hb i
      ⟨Y.val, (R.mem_lieSplitComponent.mp Y.property).1⟩
  have hfa (g : G) : f (a g : G) = f g :=
    (hexp (A g)).trans (F.apply_symm_apply _)
  have ha_self (y : R.splitComponent) : a (y : G) = y := by
    obtain ⟨Y, hY, hy⟩ := R.mem_splitComponent.mp y.property
    let Z : R.lieSplitComponent := ⟨Y, hY⟩
    have h : A (y : G) = Z := by
      change F.symm (f (y : G)) = Z
      rw [← hy, show Y = Z.val from rfl, hexp, F.symm_apply_apply]
    apply Subtype.ext
    change R.exp (A (y : G)) = (y : G)
    rw [h]
    exact hy
  have hm (g : G) : g * (a g : G)⁻¹ ∈ R.zeroGroup := by
    apply (R.mem_zeroGroup_iff_toUnits_mem_zeroHull b hcomm hb _).mpr
    apply (R.toUnits_mem_zeroHull_iff_characterLog b hcomm _).mpr
    intro i
    rw [characterLog_mul, characterLog_inv]
    change f g i + -f (a g : G) i = 0
    rw [hfa, add_neg_cancel]
  have ha_mul (x : R.zeroGroup) (y : R.splitComponent) : a ((x : G) * y) = y := by
    have hy : f ((x : G) * y) = f y := by
      funext i
      change characterLog (R.splitWeightCharacter b hcomm i) ((x : G) * y) = f y i
      have hx := (characterLog_eq_zero_iff _ _).mpr
        (R.mem_zeroGroup_iff_abs.mp x.property _ (R.continuous_splitWeightCharacter b hcomm i))
      rw [characterLog_mul, hx, zero_add]
    have h : A ((x : G) * y) = A y := congrArg F.symm hy
    apply Subtype.ext
    change R.exp (A ((x : G) * y)) = (y : G)
    rw [h]
    exact congrArg Subtype.val (ha_self y)
  let e : (R.zeroGroup × R.splitComponent) ≃ G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      invFun := fun g => (⟨g * (a g : G)⁻¹, hm g⟩, a g)
      left_inv := fun ⟨x, y⟩ => Prod.ext
        (Subtype.ext (by
          change ((x : G) * (y : G)) * (a ((x : G) * y) : G)⁻¹ = (x : G)
          rw [ha_mul, mul_inv_cancel_right]))
        (ha_mul x y)
      right_inv := fun g => inv_mul_cancel_right g (a g : G) }
  refine ⟨{ e with
    map_mul' := ?_
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := (continuous_id.mul ha.inv).subtype_mk hm |>.prodMk (ha.subtype_mk _)
  }, fun _ => rfl⟩
  intro x y
  change ((x.1 : G) * y.1) * ((x.2 : G) * y.2) = ((x.1 : G) * x.2) * ((y.1 : G) * y.2)
  have h := Subgroup.mem_center_iff.mp (hcentral x.2.property) (y.1 : G)
  rw [mul_assoc, ← mul_assoc (y.1 : G), h, mul_assoc (x.2 : G), ← mul_assoc]

private theorem isOpen_zeroGroup_in_zeroHull {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (hm : ∀ g : G, g ∈ R.zeroGroup ↔ R.toUnits g ∈ R.zeroHull b) :
    IsOpen (Subtype.val ⁻¹' (R.toUnits '' (R.zeroGroup : Set G)) : Set (R.zeroHull b)) := by
  let ι (u : R.zeroHull b) : R.hull := ⟨u, u.property.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hset : (Subtype.val ⁻¹' (R.toUnits '' (R.zeroGroup : Set G)) : Set (R.zeroHull b)) =
      ι ⁻¹' (R.toUnits.range.subgroupOf R.hull : Set R.hull) := by
    ext u
    change (∃ g ∈ R.zeroGroup, R.toUnits g = (u : 𝔸ˣ)) ↔ ∃ g, R.toUnits g = (u : 𝔸ˣ)
    exact ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩,
      fun ⟨g, h⟩ => ⟨g, (hm g).mpr (h.symm ▸ u.property), h⟩⟩
  rw [hset]
  exact R.isOpen_range.preimage hι

private theorem zeroGroup_dagger {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
    (hm : ∀ g : G, g ∈ R.zeroGroup ↔ R.toUnits g ∈ R.zeroHull b) :
    ∀ g ∈ R.zeroGroup, ∃ g' ∈ R.zeroGroup, R.toUnits g' = R.dagger.units (R.toUnits g) := by
  intro g hg
  obtain ⟨g', hg'⟩ := R.dagger_mem_range g
  refine ⟨g', (hm g').mpr ?_, hg'⟩
  rw [hg']
  exact involution_mem_characterSquareHull R.dagger R.dagger_isPositive R.dagger_mem_hull
    (splitBasisFamily_dagger R b) ((hm g).mp hg)

end Product

/-- The polynomial character-square hull, and under inner type the direct product and the
identification of the zero group with its inverse image. -/
theorem splitComponentProduct : SplitComponentProductStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R
  refine ⟨?_, ?_, ?_⟩
  · intro E H hE hH hdag d X hComm hFix hInt
    exact ⟨characterSquareEquations_polynomial hE, mem_characterSquareHull_iff hH,
      one_mem_characterSquareHull, fun _ hu _ hv => mul_mem_characterSquareHull hu hv,
      fun _ hu => inv_mem_characterSquareHull hu,
      fun _ hu => involution_mem_characterSquareHull R.dagger R.dagger_isPositive hdag hFix hu,
      fun _ hY hu => expUnit_mem_characterSquareHull_eq_zero R.dagger R.dagger_isPositive
        hComm hFix hInt hY hu⟩
  · refine ⟨R.exists_integralWeightBasis, ?_⟩
    intro d b hb
    refine ⟨characterSquareEquations_polynomial R.equations_le, mem_characterSquareHull_iff R.mem_hull,
      one_mem_characterSquareHull, fun _ hu _ hv => mul_mem_characterSquareHull hu hv,
      fun _ hu => inv_mem_characterSquareHull hu,
      fun _ hu => involution_mem_characterSquareHull R.dagger R.dagger_isPositive
        R.dagger_mem_hull (splitBasisFamily_dagger R b) hu, ?_⟩
    intro Y hY hu
    rw [R.toUnits_exp] at hu
    have hzero := expUnit_mem_characterSquareHull_eq_zero R.dagger R.dagger_isPositive
      (splitBasisFamily_commute R b) (splitBasisFamily_dagger R b) hb
      (mem_span_splitBasisFamily R b hY) hu
    exact Subtype.ext hzero
  · intro h
    have hcentral := splitComponent_le_center_of_innerType R h
    have hcomm {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent) (g : G) (i : Fin d) :
        Commute (R.toUnits g : 𝔸) (R.splitBasisFamily b i) :=
      commute_of_innerType R h g (b i)
    refine ⟨⟨hcentral, ?_⟩, ?_⟩
    · obtain ⟨_, b, hb⟩ := R.exists_integralWeightBasis
      exact exists_splitProductEquiv R b hb hcentral (hcomm b)
    · intro d b hb
      have hm := R.mem_zeroGroup_iff_toUnits_mem_zeroHull b (hcomm b) hb
      exact ⟨hm, isOpen_zeroGroup_in_zeroHull R b hm, zeroGroup_dagger R b hm⟩

end Langlands.RealReductive
