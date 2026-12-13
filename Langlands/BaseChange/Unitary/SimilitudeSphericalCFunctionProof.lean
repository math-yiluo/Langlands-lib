import Langlands.BaseChange.Unitary.PrincipalSeriesLeviIntegrals
import Langlands.BaseChange.Unitary.PrincipalSeriesResidueDegrees

/-! # Spherical c-function for unitary similitude groups

See `SimilitudeSphericalCFunctionProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl PrincipalSeries PrincipalSeries.BorelData

universe u

namespace PrincipalSeries.BorelData.BorelEmbedding

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)

/-- A Weyl-invariant ratio of half moduli vanishes in logarithmic coordinates
on a torus element whose valuation is negated by that Weyl element. -/
theorem halfModulusRatio_eq_one_of_reversed (T : TorusCoordinates BL) (x : BL.W)
    (t : BL.borel.M) (hr : e.halfModulusRatio (torusAction _ x t) = e.halfModulusRatio t)
    (hv : T.valuation (torusAction _ x t) = T.valuation t⁻¹) : e.halfModulusRatio t = 1 := by
  let χ₀ : B.UnramifiedCharacter := ⟨1, fun _ _ => rfl⟩
  have he := T.toMonoidHom_eq_of_valuation_eq (e.character χ₀) hv
  simp only [character, MonoidHom.mul_apply, MonoidHom.comp_apply, χ₀, MonoidHom.one_apply,
    one_mul, hr, map_inv] at he
  let r : ℂ := e.halfModulusRatio t
  have hnorm : (‖r‖ : ℂ) = r := by
    simp only [r, halfModulusRatio, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, ClosedSemidirect.Triple.halfModulus_apply,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
      Complex.ofReal_mul, Complex.ofReal_inv]
  have hsq : r * r = 1 := by
    exact congrArg Units.val ((congrArg (fun z => e.halfModulusRatio t * z) he).trans
      (mul_inv_cancel _))
  have h : ‖r‖ * ‖r‖ = 1 := by rw [← norm_mul, hsq, norm_one]
  have hone : ‖r‖ = 1 := by nlinarith [norm_nonneg r]
  apply Units.ext
  change r = (1 : ℂ)
  rw [← hnorm, hone, Complex.ofReal_one]

end PrincipalSeries.BorelData.BorelEmbedding

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}

theorem MatrixChart.valuation_reflection_of_hasCorootOrders {G : Type*} [Group G]
    [TopologicalSpace G] {B : BorelData G} (M : C.MatrixChart B) (T : TorusCoordinates B)
    {e : C.MatrixEntry} {s : B.W} (hs : M.model.weylPerm s = C.entryReflectionFamily e)
    {t : B.borel.M} (ht : C.HasCorootOrders e (M.incl t)) :
    T.valuation (torusAction _ s t) = T.valuation t⁻¹ := by
  apply (M.valuation_eq_iff_diagonalOrd_eq T _ _).mpr
  intro w i
  obtain ⟨j, rfl⟩ := (M.model.weylPerm s w).surjective i
  rw [M.diagonalOrd_torusAction, map_inv, C.diagonalOrd_inv_apply, hs, ht.reflection, neg_neg]

variable (C) (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
  {T : TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)}
  {R : RootData T}

section Steps

variable [LinearOrder C.unitary.W]

theorem hasCorootParameter_levi {e : C.MatrixEntry} (he : C.IsElementaryEntry e)
    {s : (C.standardLeviPrincipalSeriesBorel P).W}
    (hs : (C.standardLeviMatrixModel h2 P).weylPerm s = C.entryReflectionFamily e)
    {j : Fin R.count} (hj : R.root j = (C.leviMatrixChart h2 P).entryWeightHom T e)
    (χ : (C.standardLeviPrincipalSeriesBorel P).UnramifiedCharacter) :
    C.HasCorootParameter e (C.leviLiftCharacter P χ) (R.z χ j) := by
  intro t ht
  let u := (C.leviBorelEmbedding P).torusEquiv.symm t
  have hu : C.HasCorootOrders e ((C.leviMatrixChart h2 P).incl u) := ht
  have hv := (C.leviMatrixChart h2 P).valuation_reflection_of_hasCorootOrders T (s := s) hs hu
  have hr := (C.leviBorelEmbedding P).halfModulusRatio_eq_one_of_reversed T s u
    (C.standardLevi_halfModulusRatio_torusAction P h2 s u) hv
  rw [(C.leviMatrixChart h2 P).z_eq_of_hasCorootOrders C R he (s := s) hs hj hu χ]
  change (χ.toMonoidHom u : ℂ) =
    ((χ.toMonoidHom u * ((C.leviBorelEmbedding P).halfModulusRatio u)⁻¹ : ℂˣ) : ℂ)
  rw [hr, inv_one, mul_one]

theorem levi_hasElementarySteps (D : C.EntryDegrees T.q)
    (hR : C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P)) :
    (C.leviMatrixChart h2 P).HasElementarySteps (some P) R
      (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P) := by
  intro e he hp j hj τ ρ hτ hρ hs hx hb
  have hτP : ∀ w i, (P.blocks w).coordinateBlock (τ w i) = (P.blocks w).coordinateBlock i := by
    rw [hs]
    exact C.entryReflectionFamily_preserves_blocks hp P rfl
  have hρP := hb P rfl
  have hσ := IsMirrorFamily.mul C hτ hρ
  have hσP : ∀ w i, (P.blocks w).coordinateBlock ((τ * ρ) w i) = (P.blocks w).coordinateBlock i :=
    fun w i => (hτP w (ρ w i)).trans (hρP w i)
  refine ⟨C.leviPermRepresentative h2 P hσ hσP, C.leviPermRepresentative h2 P hρ hρP,
    C.leviPermRepresentative h2 P hτ hτP, C.weylPerm_leviPermRepresentative h2 P hσ hσP,
    C.weylPerm_leviPermRepresentative h2 P hτ hτP,
    Subtype.ext (Subtype.ext (C.permElement_mul hτ hρ)),
    levi_hasRadicalProduct P hσ hσP h2 hτ hρ hτP hρP
      (he.radicalProduct hτ hρ hs hx (he.factorsRadical hτ hs)), ?_⟩
  intro χ hχ
  apply C.levi_hasSphericalIntegral P h2 hτ hτP χ
  have hτ' := (C.weylPerm_leviPermRepresentative h2 P hτ hτP).trans hs
  exact (C.leviMatrixChart h2 P).hasSphericalIntegral_elementary hR D h2 he hp hj hτ hs _ _
    (C.hasCorootParameter_levi h2 P he hτ' hj χ) hχ

end Steps

include h2 in
theorem levi_sphericalCFunction {q : ℕ} (hq : 1 < q) (D : C.EntryDegrees q) :
    C.ForMatrixRootData (C.standardLeviPrincipalSeriesBorel P) (C.standardLeviTorusInclusion P)
      (some P) q (fun _ R => (C.standardLeviPrincipalSeriesBorel P).SphericalCFunctionStatement R) := by
  let _ := LinearOrder.lift' (Finite.exists_equiv_fin C.unitary.W).choose_spec.some
    (Finite.exists_equiv_fin C.unitary.W).choose_spec.some.injective
  refine ⟨C.exists_levi_matrixRootData h2 hq D P, ?_⟩
  intro T R hq' hR
  subst q
  have : SecondCountableTopology C.G := C.secondCountableTopology
  have : SecondCountableTopology (C.standardLevi P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  refine (C.leviMatrixChart h2 P).sphericalCFunctionStatement hR ?_ D
    (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P) ?_ ?_
    (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P)
    (C.levi_hasElementarySteps h2 P D hR)
  · intro x Q hQ
    have h : P = Q := Option.some.inj hQ
    subst Q
    exact C.standardLevi_weylPerm_preserves_blocks h2 P x
  · intro m hm
    exact Subgroup.mem_normalizer_iff.mpr fun g => Subgroup.mem_normalizer_iff.mp
      (C.principalSeriesBorel_le_normalizer_opposite h2 (show m.val ∈ C.T from hm)) g.val
  · rw [eq_bot_iff]
    intro u hu
    have h : u.val ∈ C.N ⊓ C.oppositeRadical := hu
    rw [C.N_inf_oppositeRadical, Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (Subtype.ext h)

include h2 in
theorem sphericalCFunction {q : ℕ} (hq : 1 < q) (D : C.EntryDegrees q) : C.SphericalCFunction q :=
  ⟨C.full_sphericalCFunction h2 hq D, fun P => C.levi_sphericalCFunction h2 P hq D⟩

end SimilitudeModel

/-- The spherical c-function for both groups of an unramified similitude datum
and all their standard Levi subgroups. -/
theorem unramifiedSimilitudeSphericalCFunction {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum F n) : UnramifiedSimilitudeSphericalCFunction D := by
  have h2 : IsUnit (2 : F) := (two_ne_zero (α := F)).isUnit
  have h2L : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  have hq := (LocalFieldData.ofInstances F).residueCardinality_gt_one
  exact ⟨D.base.sphericalCFunction h2 hq D.baseEntryDegrees,
    D.upper.sphericalCFunction h2L hq D.upperEntryDegrees⟩

end Langlands.BaseChange.Unitary
