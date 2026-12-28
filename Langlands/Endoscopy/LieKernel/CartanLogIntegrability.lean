import Langlands.Analysis.Local.HomogeneousPolynomialNegativePower
import Langlands.Endoscopy.LieKernel.RegularCartanConull
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.HarmonicAnalysis.UnitConjugation.CartanLogWeight
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Logarithmic discriminant weights on the Lie centralizer of a regular point -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false

namespace CartanLogIntegrability

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- On the part of `C` where the centralizer equals `C`, the discriminant is the
signed constant coefficient of the characteristic polynomial of the quotient action. -/
theorem exists_polynomial {F : Type u} [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (C : Submodule F L)
    (hC : ∀ v : C, C ≤ C.comap (LieAlgebra.ad F L v.val))
    {J : Type*} [Fintype J] (e : C ≃ₗ[F] (J → F)) :
    ∃ (P : MvPolynomial J F) (m : ℕ), P.IsHomogeneous m ∧
      ∀ v : C, LinearMap.ker (LieAlgebra.ad F L v.val) = C →
        lieDiscriminant F v.val = (-1) ^ m * MvPolynomial.eval (e v) P := by
  classical
  let A : C →ₗ[F] Module.End F (L ⧸ C) :=
    (Submodule.mapQLinear C C) ∘ₗ
      ((LieAlgebra.ad F L).toLinearMap ∘ₗ C.subtype).codRestrict (C.compatibleMaps C) hC
  let b := (Pi.basisFun F J).map e.symm
  have hrepr (v : C) : (b.repr v : J → F) = e v := by
    funext i
    exact Pi.basisFun_repr F J (e v) i
  let m := Module.finrank F (L ⧸ C)
  refine ⟨(LinearMap.polyCharpoly A b).coeff 0, m,
    LinearMap.polyCharpoly_coeff_isHomogeneous A b 0 m (zero_add m), ?_⟩
  intro v hv
  rw [RegularLocal.lieDiscriminant_eq_det C v.val hv (hC v), ← hrepr,
    LinearMap.polyCharpoly_coeff_eval, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- For a regular point `x`, almost every point `v` of its Lie centralizer, for any additive
Haar measure, is regular and has the same Lie centralizer as `x`. -/
theorem ae_regular_cartan_eq (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x)
    (dV : Measure (Cartan G x)) [dV.IsAddHaarMeasure] :
    ∀ᵐ v ∂dV, Regular G v.val ∧ Cartan G v.val = Cartan G x := by
  obtain ⟨s, hs, hW, hgood⟩ := RegularCartan.exists_bad hG x hx
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  obtain ⟨c⟩ := RegularNull.nonempty_coordinates (Cartan G x)
  have hnull : dV (⋃ W ∈ s, (W : Set (Cartan G x))) = 0 :=
    (measure_biUnion_null_iff hs.countable).2 fun W hWs =>
      RegularNull.measure_submodule_eq_zero c dV W
        fun h => hW W hWs ⟨x, RegularLocal.mem_cartan_self x⟩ (h ▸ Submodule.mem_top) rfl
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hnull
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hcon
  exact hw ⟨(hgood w hcon).1, (hgood w hcon).2.2⟩

end CartanLogIntegrability

open CartanLogIntegrability

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
open Classical in
/-- On the Lie centralizer of a regular point, every power of the logarithmic discriminant
weight is integrable on compact sets for every additive Haar measure. -/
theorem cartanLogIntegrable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (n : ℕ) (y : Space G)
    (hy : Regular G y) (dZ : Measure (Cartan G y)) (hdZ : dZ.IsAddHaarMeasure)
    (L : Set (Cartan G y)) (hL : IsCompact L) :
    IntegrableOn (fun z : Cartan G y => if Regular G z.val then
      max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F z.val))) ^ n
      else 0) L dZ := by
  classical
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨h₁, r, hr, h₂⟩ := Langlands.HarmonicAnalysis.haarAbsoluteValueComparison F
  have habs (a : F) : LocalField.residueNormalizedAbsoluteValue F a = ‖a‖ ^ r :=
    (h₁ a).symm.trans (h₂ a)
  let t := Cartan G y
  obtain ⟨e⟩ := RegularNull.nonempty_coordinates t
  have : T2Space t := e.toHomeomorph.isEmbedding.t2Space
  obtain ⟨P, m, hhom, hdet⟩ := exists_polynomial t
    (fun v => RegularLocal.cartan_le_comap v.2) e.toLinearEquiv
  have hdisc (v : t) (hv : Cartan G v.val = t) :
      lieDiscriminant F v.val = (-1) ^ m * MvPolynomial.eval (e v) P :=
    hdet v ((RegularLocal.ker_ad_eq_cartan v.val).trans hv)
  have hP : P ≠ 0 := by
    intro h0
    have h := hdisc ⟨y, RegularLocal.mem_cartan_self y⟩ rfl
    rw [h0, map_zero, mul_zero] at h
    exact hy.1 h
  obtain ⟨δ, hδ, hi⟩ := Langlands.Analysis.homogeneousPolynomialNegativePower P m hhom hP
  let Δ (v : t) : ℝ := ‖MvPolynomial.eval (e v) P‖ ^ r
  have hΔc : Continuous Δ :=
    (Real.continuous_rpow_const hr.le).comp ((MvPolynomial.continuous_eval P).comp e.continuous).norm
  have hres (v : t) (hv : Cartan G v.val = t) :
      LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F v.val) = Δ v := by
    rw [hdisc v hv, habs, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hΔc.continuousOn
  have hB' (v : t) (hv : v ∈ L) : Δ v ∈ Set.Icc 0 B :=
    ⟨Real.rpow_nonneg (norm_nonneg _) _,
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB v hv)⟩
  have := hdZ
  let ν := dZ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map dZ
  have hpres : MeasurePreserving e dZ ν := ⟨e.continuous.measurable, rfl⟩
  have hneg : IntegrableOn (fun v => Δ v ^ (-(δ / r))) L dZ := by
    have h := (hi ν).integrableOn_isCompact (hL.image e.continuous)
    have h' :=
      (hpres.integrableOn_image e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).1 h
    have heq : (fun v => Δ v ^ (-(δ / r))) =
        fun v : t => ‖MvPolynomial.eval (e v) P‖ ^ (-δ) := by
      funext v
      dsimp only [Δ]
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp
    rw [heq]
    exact h'
  have hmaj := HarmonicAnalysis.UnitConjugation.integrableOn_logPower_of_negativePower dZ
    hL.measurableSet hL.measure_lt_top.ne hΔc.measurable hB' (div_pos hδ hr) hneg n
  have hae := ae_regular_cartan_eq hG y hy dZ
  have hgm : Measurable fun v => max 1 (-Real.log (Δ v)) ^ n :=
    (measurable_const.max (Real.measurable_log.comp hΔc.measurable).neg).pow_const n
  refine Integrable.mono' hmaj ?_ ?_
  · refine hgm.aestronglyMeasurable.congr (ae_restrict_of_ae (hae.mono fun v hv => ?_))
    change _ = if Regular G v.val then _ else _
    rw [ite_eq_left hv.1, hres v hv.2]
  · refine ae_restrict_of_ae (hae.mono fun v hv => ?_)
    rw [ite_eq_left hv.1, hres v hv.2]
    have h0 : (0 : ℝ) ≤ max 1 (-Real.log (Δ v)) := zero_le_one.trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
    refine pow_le_pow_left₀ h0 (max_le ?_ ?_) n
    · linarith [abs_nonneg (Real.log (Δ v))]
    · linarith [neg_le_abs (Real.log (Δ v))]

end Langlands.Endoscopy.LieKernel
