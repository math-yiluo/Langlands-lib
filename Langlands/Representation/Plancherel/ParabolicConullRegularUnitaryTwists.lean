import Langlands.Representation.Plancherel.ParabolicRegularUnitaryTwist
import Langlands.Representation.Plancherel.DenseOpenUnitaryParameters
import Langlands.Representation.Plancherel.RationalUnitaryRegularConull

/-! # Conull normalizer-regular twists on a represented Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

universe u uV

open Aubert.General UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {G M P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (pres : ParabolicRootPresentation p l a)

local instance conullRegularTwistAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance conullRegularTwistAmbientPointTopology :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance conullRegularTwistLeviPointTopology :
    TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

variable [NonarchimedeanGroup (rationalPoints G)]

include pres in
set_option maxHeartbeats 3600000 in
/-- Finite central-character tests give an open conull set of unitary characters
for which the twists on the represented Levi are normalizer regular. -/
theorem exists_openConullRegularTwists (hG : IsConnectedReductive G)
    (π : SmoothRep.{0, u, uV} ℂ (parabolicLeviPointSubgroup p l)) [Nontrivial π]
    (ω : Subgroup.center (parabolicLeviPointSubgroup p l) →* ℂˣ)
    (hω : π.HasCentralCharacter ω)
    (meas : Measure (unitaryUnramifiedCharacters (fun a => (rationalNormCharacters M a).toMul)))
    [meas.IsHaarMeasure] :
    ∃ O : Set (unitaryUnramifiedCharacters (fun a => (rationalNormCharacters M a).toMul)),
      IsOpen O ∧ (∀ᵐ χu ∂meas, χu ∈ O) ∧
      ∀ χu ∈ O,
        let ψ := parabolicLeviUnramifiedCharactersHomeomorph pres (unitaryToUnramified M χu)
        IsNormalizerRegular (π.twist ψ.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ ψ)) := by
  classical
  have := hG.smooth
  have hM := pres.isCompatible.levi.isConnectedReductive
  have : LocallyOfFiniteType M.X.hom := by
    have := hM.smooth
    infer_instance
  let e := parabolicLeviPointHomeomorph pres
  let j : rationalPoints M →* rationalPoints G := rationalPoints.map (l ≫ p)
  have hpc := pres.isCompatible.parabolic.isClosedSubgroup
  let := hpc.mono
  have hP : (Dynamic.parabolic (CommGroupScheme.groupHom pres.splitComponentCocharacter ≫
      a ≫ l ≫ p)).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _, pres.parabolic_eq_splitComponentCocharacter⟩
  obtain ⟨n, gs, hRnorm, hRfac⟩ :=
    pres.isCompatible.levi.exists_finite_normalizer_representatives_of_dynamicParabolic hG
      pres.isCompatible.parabolic _ hP
  choose φ hφ using hRnorm
  have hmove : ∀ t, ∃ x : rationalPoints M, x ∈ Subgroup.center (rationalPoints M) ∧
      (gs t ∉ RepresentedParabolic.pointImage (l ≫ p) → ∃ α : rationalCharacters M,
        (rationalNormCharacters M α).toMul (rationalPoints.map (φ t).hom x) ≠
          (rationalNormCharacters M α).toMul x) := by
    intro t
    by_cases ht : gs t ∈ RepresentedParabolic.pointImage (l ≫ p)
    · exact ⟨1, Subgroup.one_mem _, fun h => (h ht).elim⟩
    · by_contra hcon
      push Not at hcon
      exact ht (pres.isCompatible.levi.mem_pointImage_of_normalizes_of_norm_of_dynamicParabolic
        hG _ hP (hφ t) fun y hy ψ => ((hcon y hy).2 ψ))
  choose x hxZ hα using hmove
  let ν : rationalCharacters M → (rationalPoints M →* ℝ≥0ˣ) :=
    fun ψ => (rationalNormCharacters M ψ).toMul
  have hem (m : rationalPoints M) (hm : m ∈ Subgroup.center (rationalPoints M)) :
      e m ∈ Subgroup.center (parabolicLeviPointSubgroup p l) := by
    rw [← Subgroup.map_center_eq e.toMulEquiv]
    exact Subgroup.mem_map_of_mem _ hm
  let ex : Fin n → Subgroup.center (parabolicLeviPointSubgroup p l) :=
    fun t => ⟨e (x t), hem _ (hxZ t)⟩
  let ey : Fin n → Subgroup.center (parabolicLeviPointSubgroup p l) :=
    fun t => ⟨e (rationalPoints.map (φ t).hom (x t)),
      hem _ (rationalPoints_map_iso_mem_center (φ t) (hxZ t))⟩
  let κ : Fin n → ℂˣ := fun t => ω (ex t) * (ω (ey t))⁻¹
  let b : Fin n → rationalPoints M := fun t => rationalPoints.map (φ t).hom (x t) * (x t)⁻¹
  let f : Fin n → unramifiedRegularFunctions ν :=
    fun t => unramifiedEvaluationRegular ν (b t) - algebraMap ℂ _ (κ t : ℂ)
  let s : Finset (Fin n) :=
    Finset.univ.filter (fun t => gs t ∉ RepresentedParabolic.pointImage (l ≫ p))
  have hf : ∀ t ∈ s, f t ≠ 0 := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    obtain ⟨α, hα'⟩ := hα t ht'
    apply unramifiedEvaluationRegular_sub_algebraMap_ne_zero (b t) α
    intro h1
    apply hα'
    have h2 : ν α (b t) = 1 := h1
    simp only [b, map_mul, map_inv] at h2
    exact mul_inv_eq_one.mp h2
  let O : Set (unitaryUnramifiedCharacters ν) :=
    ⋂ t ∈ s, {z | rationalUnitaryRegularRestriction M (f t) z ≠ 0}
  have hopen : IsOpen O := by
    apply isOpen_biInter_finset
    intro t ht
    exact isOpen_ne_fun ((continuous_unramifiedRegularFunction ν (f t)).comp
      (continuous_subtype_val.subtype_mk (fun z => z.property.1))) continuous_const
  have hae : ∀ᵐ z ∂meas, z ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq, Filter.eventually_all_finset]
    exact fun t ht => ae_rationalUnitaryRegularRestriction_ne_zero M hM meas (f t) (hf t ht)
  refine ⟨O, hopen, hae, ?_⟩
  intro χu hχuO
  have hχu (t : Fin n) (ht : t ∈ s) : (f t).val ⟨χu.val, χu.property.1⟩ ≠ 0 :=
    Set.mem_iInter₂.mp hχuO t ht
  let χ0 : unramifiedCharacters ν := ⟨χu.val, χu.property.1⟩
  let ψ := parabolicLeviUnramifiedCharactersHomeomorph pres χ0
  change IsNormalizerRegular (π.twist ψ.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ ψ))
  let ψ0 := ψ.val.toMonoidHom
  have hψ0 := unramifiedCharacter_isOpen_ker (parabolicLeviRationalNormCharacters pres) ψ
  have : Nontrivial (π.twist ψ0 hψ0) := inferInstanceAs (Nontrivial π)
  apply isNormalizerRegular_of_centralCharacter _ _ (twist_hasCentralCharacter π ω hω ψ0 hψ0)
  intro ng hng heq
  obtain ⟨φg, hφg⟩ := exists_leviIso_of_mem_normalizer pres ng.1 ng.2
  obtain ⟨t, mm, hfac⟩ := hRfac ng.1 φg hφg
  have ht : gs t ∉ RepresentedParabolic.pointImage (l ≫ p) := by
    intro h
    apply hng
    change (ng : rationalPoints G) ∈ RepresentedParabolic.pointImage (l ≫ p)
    rw [hfac]
    exact Subgroup.mul_mem _ h ⟨mm, rfl⟩
  have hts : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  apply hχu t hts
  have h1 : j (rationalPoints.map (φ t).hom (x t)) = gs t * j (x t) * (gs t)⁻¹ := by
    have h := congrArg (fun q => rationalPoints.map q (x t)) (hφ t)
    rw [RepresentedParabolic.pointMap_comp_apply (φ t).hom (l ≫ p)] at h
    rw [show j (rationalPoints.map (φ t).hom (x t)) =
        rationalPoints.map (l ≫ p) (rationalPoints.map (φ t).hom (x t)) from rfl, h,
      rationalPoints_map_comp_innerIso]
  have h2 : j (x t) * j mm = j mm * j (x t) := by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hxZ t) mm]
  have hconj : (ng : rationalPoints G)⁻¹ * j (rationalPoints.map (φ t).hom (x t)) * ng =
      j (x t) := by
    rw [h1, hfac]
    calc (gs t * j mm)⁻¹ * (gs t * j (x t) * (gs t)⁻¹) * (gs t * j mm)
        = (j mm)⁻¹ * (j (x t) * j mm) := by group
      _ = j (x t) := by rw [h2]; group
  have hcc : Subgroup.centerCongr (normalizerConjugation ng).toMulEquiv (ey t) = ex t := by
    apply Subtype.ext
    apply Subtype.ext
    exact hconj
  have hval := congrArg (fun c : Subgroup.center (parabolicLeviPointSubgroup p l) →* ℂˣ =>
    c (ey t)) heq
  change ((ψ0.comp (Subgroup.center _).subtype) * ω)
      (Subgroup.centerCongr (normalizerConjugation ng).toMulEquiv (ey t)) =
    ((ψ0.comp (Subgroup.center _).subtype) * ω) (ey t) at hval
  rw [hcc] at hval
  have hψe (m : rationalPoints M) : ψ0 (e m) = χu.val m := by
    change χu.val (e.symm (e m)) = χu.val m
    rw [e.symm_apply_apply]
  have key : χu.val (b t) = κ t := by
    have hb : χu.val (b t) = ψ0 (e (rationalPoints.map (φ t).hom (x t))) *
        (ψ0 (e (x t)))⁻¹ := by
      rw [hψe, hψe]
      exact map_mul_inv χu.val _ _
    rw [hb]
    change ψ0 (e (x t)) * ω (ex t) = ψ0 (e (rationalPoints.map (φ t).hom (x t))) * ω (ey t)
      at hval
    change _ = ω (ex t) * (ω (ey t))⁻¹
    rw [mul_inv_eq_iff_eq_mul, mul_comm, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact hval.symm
  change (χu.val (b t) : ℂ) - (κ t : ℂ) = 0
  rw [key, sub_self]


end Langlands.Plancherel
