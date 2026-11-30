import Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteRegroupingProof
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Intrinsic isotypic components of a unitary Hilbert sum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open ContinuousLinearMap (adjoint)
open Langlands.TraceFormula.IsotypicTrace

universe uG uE

private theorem unitarilyEquivalent_of_nonzero_projection
    {G : Type uG} [Group G]
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)) (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    {Q R : Submodule ℂ E} (hQ : IsIrreducibleInvariantSubspace π Q)
    (hR : IsIrreducibleInvariantSubspace π R) [CompleteSpace R]
    (hnonzero : R.orthogonalProjectionOnto ∘L Q.subtypeL ≠ 0) :
    UnitarilyEquivalentSubspaces π Q R hQ.2.2.1 := by
  let : CompleteSpace Q := hQ.2.1.completeSpace_coe
  let : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hQ.1
  let πQ := restrictAction π Q hQ.2.2.1
  let πR := restrictAction π R hR.2.2.1
  let T : Q →L[ℂ] R := R.orthogonalProjectionOnto ∘L Q.subtypeL
  have hT (g : G) (x : Q) : T (πQ g x) = πR g (T x) := by
    apply Subtype.ext
    exact starProjection_commute π hπ R g (hR.2.2.1 g) (hR.2.2.1 g⁻¹) x
  have hTadj (g : G) (y : R) : adjoint T (πR g y) = πQ g (adjoint T y) :=
    Archimedean.adjoint_mem_boundedIntertwiners πQ πR
      (restrictAction_inner π Q hQ.2.2.1 hπ) (restrictAction_inner π R hR.2.2.1 hπ)
      ⟨T, hT⟩ g y
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute πQ
    (restrictAction_inner π Q hQ.2.2.1 hπ)
    ⟨inferInstance, restrictAction_irreducible π Q hQ.2.2.1 hQ.2.2.2⟩
    (adjoint T ∘L T) (fun g => ContinuousLinearMap.ext fun x => by
      change adjoint T (T (πQ g x)) = πQ g (adjoint T (T x))
      rw [hT, hTadj])
  have hcNorm : ‖c‖ = ‖T‖ ^ 2 := by
    simpa only [hc, norm_smul, ContinuousLinearMap.norm_id, mul_one, pow_two]
      using T.norm_adjoint_comp_self
  have hnorm (x : Q) : ‖T x‖ = ‖T‖ * ‖x‖ := by
    have hinner : inner ℂ (T x) (T x) = c * inner ℂ x x := by
      rw [← T.adjoint_inner_right]
      change inner ℂ x ((adjoint T ∘L T) x) = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    apply (sq_eq_sq₀ (norm_nonneg (T x)) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mp
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_norm, hcNorm, mul_pow] using congrArg norm hinner
  let s : ℂ := (‖T‖⁻¹ : ℝ)
  have hs : ‖s‖ = ‖T‖⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T)))
  have hnorm_ne : ‖T‖ ≠ 0 := (norm_ne_zero_iff (a := T)).mpr hnonzero
  let U : Q →ₗᵢ[ℂ] R :=
    { toLinearMap := s • T.toLinearMap
      norm_map' := fun x => by
        change ‖s • T x‖ = ‖x‖
        rw [norm_smul, hs, hnorm, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul] }
  have hU (g : G) (x : Q) : U (πQ g x) = πR g (U x) := by
    change s • T (πQ g x) = πR g (s • T x)
    rw [hT, map_smul]
  have hclosed : IsClosed (U.toLinearMap.range : Set R) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have hinv : ∀ g, ∀ y ∈ U.toLinearMap.range, πR g y ∈ U.toLinearMap.range := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨πQ g x, hU g x⟩
  rcases restrictAction_irreducible π R hR.2.2.1 hR.2.2.2 _ hclosed hinv with hbot | htop
  · obtain ⟨x, hx⟩ := exists_ne (0 : Q)
    have hxRange : U x ∈ U.toLinearMap.range := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hxRange
    exact (hx (U.injective (hxRange.trans U.map_zero.symm))).elim
  · exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp htop),
      fun g x => congrArg Subtype.val (hU g x)⟩

/-- Regroup a unitary Hilbert sum into the intrinsic isotypic components. -/
theorem unitaryIsotypicHilbertSum : UnitaryIsotypicHilbertSumStatement.{uG, uE} := by
  classical
  intro G _ E _ _ _ π hπ A hA hSum hMultiplicity
  let invariant (P : Submodule ℂ E) (hP : P ∈ A) := (hA P hP).2.2.1
  let (P : A) : CompleteSpace P.val := (hA P.val P.property).2.1.completeSpace_coe
  let s := subspaceUnitarySetoid π invariant
  let label : A → Quotient s := Quotient.mk s
  let C (b : Quotient s) := ⨆ P : {P : A // label P = b}, P.val.val
  have hFinite (b : Quotient s) : Finite {P : A // label P = b} := by
    refine Quotient.inductionOn b ?_
    intro P
    let D : Set (Submodule ℂ E) :=
      {R | R ∈ A ∧ UnitarilyEquivalentSubspaces π P.val R (invariant P.val P.property)}
    let : Finite D := (hMultiplicity P.val P.property (invariant P.val P.property)).to_subtype
    let toD (R : {R : A // label R = label P}) : D :=
      ⟨R.val.val, R.val.property, show s.r P R.val from Quotient.exact R.property.symm⟩
    apply Finite.of_injective toD
    intro R S h
    have hval : R.val.val = S.val.val := congrArg (fun v : D => v.val) h
    exact Subtype.ext (Subtype.ext hval)
  let (b : Quotient s) : Finite {P : A // label P = b} := hFinite b
  let (b : Quotient s) : Fintype {P : A // label P = b} := Fintype.ofFinite _
  obtain ⟨hGrouped, hInvariant, hClosed, hProjection⟩ :=
    orthogonalHilbertSumFiniteRegrouping ℂ E A (Quotient s) (fun P => P.val) label hSum
  let (b : Quotient s) : CompleteSpace (C b) := (hClosed b).completeSpace_coe
  refine ⟨hFinite, hClosed, hGrouped, ?_, hProjection, ?_⟩
  · intro g b x hx
    exact hInvariant (π g).toLinearMap (fun P => invariant P.val P.property g) b x hx
  · intro P
    refine le_antisymm (iSup_le fun R => ?_) (sSup_le ?_)
    · apply le_sSup
      exact ⟨hA R.val.val R.val.property, show s.r R.val P from Quotient.exact R.property⟩
    · rintro Q ⟨hQ, hQP⟩ x hx
      have hResidual :
          x - (C (label P)).starProjection x ∈ ⨅ R : A, R.valᗮ := by
        apply (Submodule.mem_iInf (fun R : A => R.valᗮ)).mpr
        intro R
        by_cases hRP : label R = label P
        · exact Submodule.orthogonal_le
            (le_iSup (fun i : {i : A // label i = label P} => i.val.val) ⟨R, hRP⟩)
            (Submodule.sub_starProjection_mem_orthogonal x)
        · have hZero : R.val.orthogonalProjectionOnto ∘L Q.subtypeL = 0 := by
            by_contra hNonzero
            have hQR := unitarilyEquivalent_of_nonzero_projection π hπ hQ
              (hA R.val R.property) hNonzero
            exact hRP (Quotient.sound (show s.r R P from hQR.symm.trans hQP))
          have hxOrtho : x ∈ R.valᗮ :=
            (Submodule.orthogonalProjectionOnto_comp_subtypeL_eq_zero_iff.mp hZero).symm hx
          have hRle : R.val ≤ C (label R) :=
            le_iSup (fun i : {i : A // label i = label R} => i.val.val) ⟨R, rfl⟩
          have hOrtho : C (label P) ≤ R.valᗮ :=
            (hGrouped.OrthogonalFamily.isOrtho (Ne.symm hRP)).mono_right hRle
          exact R.valᗮ.sub_mem hxOrtho
            (hOrtho ((C (label P)).starProjection_apply_mem x))
      have hDense : (⨆ R : A, R.val).topologicalClosure = ⊤ := by
        simpa only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using
          hSum.OrthogonalFamily.range_linearIsometry.symm.trans
            (LinearMap.range_eq_top.mpr hSum.surjective_isometry)
      rw [Submodule.iInf_orthogonal, ← Submodule.orthogonal_closure, hDense,
        Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hResidual
      rw [hResidual]
      exact (C (label P)).starProjection_apply_mem x

end Langlands.Analysis
