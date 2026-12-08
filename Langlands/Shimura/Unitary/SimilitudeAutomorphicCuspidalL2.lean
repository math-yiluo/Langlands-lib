import Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphicMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.SimilitudeNoProperParabolic
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Global.AdelicCanonicalContinuousL2

/-! # Harris automorphic forms with trivial positive real character as classical cusp forms

See `SimilitudeAutomorphicCuspidalL2.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology NNReal
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors IsDedekindDomain

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### The canonical split centre consists of positive real scalars -/

/-- The identity character of `𝔾_m` evaluates a point to its unit. -/
private theorem characterValue_id_gm'
    (x : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp) :
    Lie.characterValue (𝟙 (Gm (Spec (CommRingCat.of ℚ)))) x =
      Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) x := by
  change Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ))
    (x ≫ (CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of ℚ))))).hom.hom) = _
  change Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) (x ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- The positive real idele `t` has infinite component `t` and finite component `1`. -/
private theorem positiveIdele_components' (t : ℝ≥0ˣ) :
    AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val =
      RationalRealAdelicPoints.infiniteRealAlgebraMap ((t : ℝ≥0) : ℝ) ∧
    AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val = 1 := by
  refine ⟨?_, ?_⟩
  · funext v
    have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
    change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace ((t : ℝ≥0) : ℝ) = _
    rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
    rfl
  · rfl

omit [IsScalarTower E K A] in
/-- **The split centre `A_G` consists of positive real scalars.** For a division datum, every
element of the canonical split-centre subgroup of `GG(𝔸)` has archimedean component a positive
real scalar of `GG(ℝ)` and finite component `1`. -/
theorem exists_realScalar_of_mem_canonicalSubgroup (hD : D.IsDivision)
    {z : AdelicGroupPoints ℚ D.rationalGroupScheme}
    (hz : z ∈ canonicalSubgroup ℚ D.rationalGroupScheme) :
    ∃ (t : ℝ) (ht : 0 < t), D.adelicPointsContinuousEquiv z = (D.realScalar t ht.ne', 1) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  let S := SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
  have hS : IsSplitComponent S :=
    SchemeModel.scalarTorus_isSplitComponent D.rationalBasis D.rationalInvolution hD
  rw [← imageSubgroup_eq_canonicalSubgroup hS] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨t', ht'⟩ := (PositiveRealTorus.mem_intrinsicSubgroup_iff ℚ _ y).mp hy
    (𝟙 (Gm (Spec (CommRingCat.of ℚ))))
  rw [characterValue_id_gm'] at ht'
  let a : Ideles ℚ := PositiveRealIdeles.full ℚ t'
  have hy' : Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) y = a :=
    ht'.symm
  have ht : 0 < ((t' : ℝ≥0) : ℝ) := by
    have : (t' : ℝ≥0) ≠ 0 := t'.ne_zero
    positivity
  refine ⟨((t' : ℝ≥0) : ℝ), ht, ?_⟩
  change D.adelicPointsContinuousEquiv (y ≫ S.hom.hom) = _
  have hA : SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
      (CommAlgCat.of ℚ (Adeles ℚ)) (y ≫ S.hom.hom) =
      (D.rationalInvolution.baseChange (Adeles ℚ)).scalarSimilitude a := by
    rw [SchemeModel.affinePointsEquiv_scalarTorus, hy']
  have hmap {T : CommAlgCat ℚ} (f : CommAlgCat.of ℚ (Adeles ℚ) ⟶ T) :
      SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution T
          (D.rationalGroupScheme.affinePointMap f (y ≫ S.hom.hom)) =
        D.rationalInvolution.pointsMap f.hom
          (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution _ (y ≫ S.hom.hom)) :=
    SchemeModel.affinePointsEquiv_naturality D.rationalBasis D.rationalInvolution f (y ≫ S.hom.hom)
  obtain ⟨hinf, hfin⟩ := positiveIdele_components' t'
  have hI : AdelicGroupPoints.infinite ℚ D.rationalGroupScheme (y ≫ S.hom.hom) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (X := Adeles ℚ)
          (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (y ≫ S.hom.hom) := rfl
  have hF : AdelicGroupPoints.finite ℚ D.rationalGroupScheme (y ≫ S.hom.hom) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (X := Adeles ℚ)
          (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (y ≫ S.hom.hom) := rfl
  rw [adelicPointsContinuousEquiv_apply, hI, hF]
  apply Prod.ext
  · have := D.finite_rat
    change D.rationalInvolution.pointsMap
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
        (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
          (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) _) = _
    rw [hmap, hA, pointsMap_scalarSimilitude,
      pointsMap_scalarSimilitude]
    change _ = (D.rationalInvolution.baseChange ℝ).scalarSimilitude (Units.mk0 _ ht.ne')
    congr 1
    apply Units.ext
    change RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm
      (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) a.val) = _
    rw [hinf]
    exact RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm_apply_apply _
  · change SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
        (CommAlgCat.of ℚ (FiniteAdeles ℚ)) _ = 1
    rw [hmap, hA, pointsMap_scalarSimilitude]
    have h1 : Units.map (AlgHom.snd ℚ (InfiniteAdeleRing ℚ)
        (FiniteAdeleRing (𝓞 ℚ) ℚ)).toRingHom.toMonoidHom a = 1 :=
      Units.ext hfin
    exact (congrArg (D.rationalInvolution.baseChange (FiniteAdeles ℚ)).scalarSimilitude h1).trans
      (_root_.map_one _)

/-! ### Continuity of automorphic forms -/

omit [IsScalarTower ℚ K A] in
/-- **Automorphic forms are continuous** on `GG(ℝ) × GG(𝔸_f)`: smooth in the archimedean
variable and locally constant in the finite adelic variable. -/
theorem continuous_of_mem_automorphicForms {f : D.AdelicPoints → ℂ}
    (hf : f ∈ D.automorphicForms C) : Continuous f := by
  obtain ⟨hs, -, ⟨L, hL⟩, -, -⟩ := (D.mem_automorphicForms_iff C f).mp hf
  have := D.finite_rat
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hslice : Continuous fun x => f (x, p.2) :=
    KottwitzReal.continuous_of_isSmoothReal D.rationalInvolution (hs p.2)
  have hopen : IsOpen ((fun q : D.AdelicPoints => p.2⁻¹ * q.2) ⁻¹'
      (L.subgroup : Set D.rationalInvolution.FiniteAdelicPoints)) :=
    L.openSubgroup.isOpen.preimage (continuous_const.mul continuous_snd)
  have hev : (fun q : D.AdelicPoints => f (q.1, p.2)) =ᶠ[𝓝 p] f := by
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    have h := hL _ hq (q.1, p.2)
    simp only [mul_inv_cancel_left] at h
    exact h.symm
  exact (hslice.comp continuous_fst).continuousAt.congr hev

/-! ### Finiteness under a group containing `K_c` with finite index -/

omit [IsScalarTower E K A] in
/-- If every element of `Kinf'` lies in one of finitely many cosets `(r j)⁻¹ Kinf`, finiteness
under right translation by `Kinf` implies finiteness under `Kinf'`. -/
theorem IsInfiniteSubgroupFiniteFunction.of_cosets
    {Kinf Kinf' : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)} {m : ℕ}
    (r : Fin m → InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)
    (hr : ∀ x ∈ Kinf', ∃ j, r j * x ∈ Kinf) {φ : AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hK : IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf φ) :
    IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf' φ := by
  unfold IsInfiniteSubgroupFiniteFunction at hK ⊢
  set S := Submodule.span ℂ (Set.range fun k : Kinf =>
    fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
      φ (g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme k))
  let T : Fin m → (AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) →ₗ[ℂ]
      (AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) := fun j =>
    LinearMap.funLeft ℂ ℂ fun g => g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme (r j)⁻¹
  have hle : Submodule.span ℂ (Set.range fun k : Kinf' =>
      fun g : AdelicGroupPoints ℚ D.rationalGroupScheme =>
        φ (g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme k)) ≤ ⨆ j, S.map (T j) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := hr x x.2
    apply Submodule.mem_iSup_of_mem j
    refine ⟨fun g => φ (g * AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme (r j * x)),
      Submodule.subset_span ⟨⟨_, hj⟩, rfl⟩, ?_⟩
    funext g
    simp only [T, LinearMap.funLeft_apply, _root_.map_mul, _root_.map_inv, mul_assoc,
      inv_mul_cancel_left]
  exact Submodule.finiteDimensional_of_le hle

/-! ### The group-scheme function of an automorphic form -/

section GroupSchemeFunction

variable {f : D.AdelicPoints → ℂ}

/-- Left invariance of the pulled-back function under `A_G GG(ℚ)`, for an automorphic form
invariant under the positive real scalars. -/
theorem isLeftInvariantUnder_canonicalRationalSubgroup (hD : D.IsDivision)
    (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p) :
    IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) (f ∘ D.adelicPointsContinuousEquiv) := by
  obtain ⟨-, hrat, -, -, -⟩ := (D.mem_automorphicForms_iff C f).mp hf
  let Stab : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme) :=
    { carrier := {x | ∀ g, (f ∘ D.adelicPointsContinuousEquiv) (x * g) =
        (f ∘ D.adelicPointsContinuousEquiv) g}
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      one_mem' := fun g => by rw [one_mul]
      inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
  have hle : canonicalRationalSubgroup ℚ D.rationalGroupScheme ≤ Stab := by
    refine sup_le ?_ ?_
    · intro z hz g
      obtain ⟨t, ht, hzt⟩ := D.exists_realScalar_of_mem_canonicalSubgroup hD hz
      simp only [Function.comp_apply, _root_.map_mul, hzt]
      rw [← hχ t ht (D.adelicPointsContinuousEquiv g)]
      congr 1
      apply Prod.ext
      · exact ((D.rationalInvolution.baseChange ℝ).scalarSimilitude_commute
          (Units.mk0 t ht.ne') _).eq
      · exact one_mul _
    · rintro _ ⟨q, rfl⟩ g
      simp only [Function.comp_apply, _root_.map_mul]
      rw [adelicPointsContinuousEquiv_rational]
      exact hrat _ _
  exact fun x hx => hle hx

/-- **Smoothness of the pulled-back function.** -/
theorem isAdelicSmoothFunction_comp
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hf : f ∈ D.automorphicForms C) :
    IsAdelicSmoothFunction ℚ D.rationalGroupScheme (f ∘ D.adelicPointsContinuousEquiv) := by
  obtain ⟨hs, -, ⟨L, hL⟩, -, -⟩ := (D.mem_automorphicForms_iff C f).mp hf
  refine ⟨(D.continuous_of_mem_automorphicForms C hf).comp
    D.adelicPointsContinuousEquiv.continuous, fun b => ?_, ?_⟩
  · have h := D.isPlotSmooth_slice hsmooth ⟨f, hs⟩ (D.finiteAdelicPointsContinuousEquiv b)
    have he := D.adelicFunctionEquiv_slice (f ∘ D.adelicPointsContinuousEquiv)
      (D.finiteAdelicPointsContinuousEquiv b)
    rw [ContinuousMulEquiv.symm_apply_apply] at he
    rw [← he]
    convert h using 2
    simp
  · refine ⟨L.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom,
      L.openSubgroup.isOpen.preimage D.finiteAdelicPointsContinuousEquiv.continuous,
      fun l hl g => ?_⟩
    simp only [Function.comp_apply, _root_.map_mul, adelicPointsContinuousEquiv_ofFinite]
    have h := hL _ hl (D.adelicPointsContinuousEquiv g)
    rw [← h]
    exact congrArg f (Prod.ext (mul_one _) rfl)

/-- **Finiteness under the compact part of `K_∞`.** -/
theorem isInfiniteSubgroupFiniteFunction_infiniteArchimedeanCompact
    (hf : f ∈ D.automorphicForms C) :
    IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme (D.infiniteArchimedeanCompact C)
      (f ∘ D.adelicPointsContinuousEquiv) := by
  obtain ⟨hs, -, -, hK, -⟩ := (D.mem_automorphicForms_iff C f).mp hf
  let S := orbitSpan (D.archimedeanTranslation C) (⟨f, hs⟩ : D.smoothFunctions)
  have : FiniteDimensional ℂ S := hK
  let T : D.smoothFunctions →ₗ[ℂ] (AdelicGroupPoints ℚ D.rationalGroupScheme → ℂ) :=
    D.adelicFunctionEquiv.symm.toLinearMap ∘ₗ D.smoothFunctions.subtype
  unfold IsInfiniteSubgroupFiniteFunction
  refine Submodule.finiteDimensional_of_le (S₂ := S.map T) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hk : D.infiniteAdelicPointsContinuousEquiv k ∈ D.archimedeanCentralizer C := k.2.1
  refine ⟨D.archimedeanTranslation C ⟨_, hk⟩ ⟨f, hs⟩,
    Submodule.subset_span ⟨⟨_, hk⟩, rfl⟩, ?_⟩
  funext g
  change (D.realTranslation (D.infiniteAdelicPointsContinuousEquiv k) ⟨f, hs⟩ :
      D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g) = _
  rw [realTranslation_apply_coe]
  simp only [Function.comp_apply, _root_.map_mul, adelicPointsContinuousEquiv_ofInfinite]
  exact congrArg f (Prod.ext rfl (mul_one _).symm)

/-- **Finiteness under any subgroup of the maximal compact `infiniteRealMaximalCompact C`.**
The compact part `K_c` has at most two cosets in `harrisRealMaximalCompact D C`. -/
theorem isInfiniteSubgroupFiniteFunction_of_le_infiniteRealMaximalCompact
    {Kinf : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
    (hle : Kinf ≤ D.infiniteRealMaximalCompact C) (hf : f ∈ D.automorphicForms C) :
    IsInfiniteSubgroupFiniteFunction ℚ D.rationalGroupScheme Kinf
      (f ∘ D.adelicPointsContinuousEquiv) := by
  obtain ⟨m, r, hr⟩ := KottwitzReal.exists_harrisRealMaximalCompact_cosetRepresentatives D C
  refine IsInfiniteSubgroupFiniteFunction.of_cosets D
    (fun j => D.infiniteAdelicPointsContinuousEquiv.symm (r j)) (fun x hx => ?_)
    (D.isInfiniteSubgroupFiniteFunction_infiniteArchimedeanCompact C hf)
  have hx' : D.infiniteAdelicPointsContinuousEquiv x ∈ KottwitzReal.harrisRealMaximalCompact D C :=
    hle hx
  obtain ⟨j, hj, -⟩ := hr (⟨_, hx'⟩ : KottwitzReal.harrisRealMaximalCompact D C)⁻¹
  refine ⟨j, ?_⟩
  change D.infiniteAdelicPointsContinuousEquiv
    (D.infiniteAdelicPointsContinuousEquiv.symm (r j) * x) ∈ D.archimedeanCompact C
  rw [_root_.map_mul, ContinuousMulEquiv.apply_symm_apply]
  have hj' := (D.archimedeanCompact C).inv_mem (Subgroup.mem_subgroupOf.mp hj)
  simpa [mul_inv_rev] using hj'

/-- **`𝔷`-finiteness of the pulled-back function.** -/
theorem isCenterFiniteFunction_comp
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    (hf : f ∈ D.automorphicForms C) :
    IsCenterFiniteFunction ℚ D.rationalGroupScheme hsmooth hcalc
      (f ∘ D.adelicPointsContinuousEquiv) := by
  obtain ⟨hs, -, -, -, hZ⟩ := (D.mem_automorphicForms_iff C f).mp hf
  rw [D.isCenterFinite_iff_adelicSlice C hsmooth hcalc] at hZ
  obtain ⟨J, hJ, hz⟩ := hZ
  refine ⟨J, hJ, fun z hzJ b hb => ?_⟩
  have hslice : D.adelicSlice hsmooth (D.finiteAdelicPointsContinuousEquiv b) ⟨f, hs⟩ =
      ⟨functionInfiniteSlice ℚ D.rationalGroupScheme (f ∘ D.adelicPointsContinuousEquiv) b,
        hb⟩ := by
    apply Subtype.ext
    have he := D.adelicFunctionEquiv_slice (f ∘ D.adelicPointsContinuousEquiv)
      (D.finiteAdelicPointsContinuousEquiv b)
    rw [ContinuousMulEquiv.symm_apply_apply] at he
    change _ = functionInfiniteSlice ℚ D.rationalGroupScheme (f ∘ D.adelicPointsContinuousEquiv) b
    rw [← he]
    funext a
    simp
  rw [← hslice]
  exact hz z hzJ _

end GroupSchemeFunction


/-! ### The function on the canonical quotient -/

section CanonicalQuotientFunction

variable {f : D.AdelicPoints → ℂ}

/-- The pulled-back function of an automorphic form invariant under the positive real scalars,
as a continuous function on the canonical quotient `A_G GG(ℚ) \ GG(𝔸)`. -/
def canonicalQuotientFunction (hD : D.IsDivision) (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p) :
    C(CanonicalQuotient ℚ D.rationalGroupScheme, ℂ) :=
  ⟨LeftCosetSpace.lift (canonicalRationalSubgroup ℚ D.rationalGroupScheme)
      (f ∘ D.adelicPointsContinuousEquiv)
      (fun c x => D.isLeftInvariantUnder_canonicalRationalSubgroup C hD hf hχ c c.2 x),
    LeftCosetSpace.continuous_lift _ _ _
      ((D.continuous_of_mem_automorphicForms C hf).comp D.adelicPointsContinuousEquiv.continuous)⟩

@[simp] theorem canonicalQuotientFunction_mk (hD : D.IsDivision) (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p)
    (g : AdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.canonicalQuotientFunction C hD hf hχ
        (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ D.rationalGroupScheme) g) =
      f (D.adelicPointsContinuousEquiv g) :=
  rfl

/-- **The pulled-back function is automorphic.** Moderate growth holds with exponent `0`: the
function is bounded, since it descends to the compact canonical quotient. -/
theorem isAutomorphicFunctionOn_comp (hD : D.IsDivision)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth)
    {Kinf : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
    (hle : Kinf ≤ D.infiniteRealMaximalCompact C) {N : ℕ}
    (rho : MatrixRepresentation D.rationalGroupScheme (Fin N)) (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p) :
    IsAutomorphicFunctionOn ℚ D.rationalGroupScheme hsmooth hcalc
      (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme) Kinf rho
      (f ∘ D.adelicPointsContinuousEquiv) := by
  refine ⟨fun x hx g => D.isLeftInvariantUnder_canonicalRationalSubgroup C hD hf hχ x
      (Subgroup.mem_sup_right hx) g,
    D.isAdelicSmoothFunction_comp C hsmooth hf,
    D.isInfiniteSubgroupFiniteFunction_of_le_infiniteRealMaximalCompact C hle hf,
    D.isCenterFiniteFunction_comp C hsmooth hcalc hf, ?_⟩
  have := (D.compactCanonicalRationalQuotients C hD).2
  set q := D.canonicalQuotientFunction C hD hf hχ
  refine ⟨‖q‖ + 1, by positivity, 0, fun g => ?_⟩
  rw [Real.rpow_zero, mul_one]
  calc ‖(f ∘ D.adelicPointsContinuousEquiv) g‖ =
        ‖q (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ D.rationalGroupScheme) g)‖ := rfl
    _ ≤ ‖q‖ := q.norm_coe_le_norm _
    _ ≤ ‖q‖ + 1 := le_add_of_nonneg_right zero_le_one

end CanonicalQuotientFunction


/-! ### Forms of trivial positive real character as square-integrable cusp forms -/

section CuspForm

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  (hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth) {N : ℕ}
  (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {Kinf : Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK : Langlands.CompactIwasawa.IsMaximalCompact Kinf)
  (hle₁ : D.infiniteArchimedeanCompact C ≤ Kinf) (hle₂ : Kinf ≤ D.infiniteRealMaximalCompact C)

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "hμ₀" =>
  canonicalMeasure_rightInvariant ℚ D.rationalGroupScheme centralSplitTorusCharacter hG
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1

/-- An automorphic form invariant under the positive real scalars as a cusp form on the group
scheme `GG`; the cusp condition is vacuous since `GG` has no proper rational parabolic
subgroup. -/
def adelicCuspidalForm {f : D.AdelicPoints → ℂ} (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p) :
    AdelicCuspidalForms ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN :=
  let h := D.isAutomorphicFunctionOn_comp C hD hsmooth hcalc hle₂ rho hf hχ
  ⟨ofRationalSmoothFunction ℚ GG _ h.1 h.2.1,
    (mem_adelicCuspidalSubrepresentation ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN _).mpr
      ⟨(isAutomorphicFunctionOn_evaluate_iff ℚ GG hsmooth hcalc rho Kinf _).mp h,
        fun P => (D.isEmpty_properRationalParabolic hD hG).elim P⟩⟩

include hle₂ in
/-- The function on the canonical quotient is a square-integrable cusp form. -/
theorem canonicalQuotientFunction_mem_cuspidalFormL2 {f : D.AdelicPoints → ℂ}
    (hf : f ∈ D.automorphicForms C)
    (hχ : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints), f (p.1 * D.realScalar t ht.ne', p.2) = f p) :
    D.canonicalQuotientFunction C hD hf hχ ∈
      quotientCuspidalFormL2Subrepresentation ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
        μ₀ hμ₀ := by
  rw [mem_quotientCuspidalFormL2Subrepresentation]
  refine ⟨⟨D.adelicCuspidalForm C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ hf hχ, rfl⟩, ?_⟩
  have := (D.compactCanonicalRationalQuotients C hD).2
  exact (MeasureTheory.Lp.memLp (canonicalContinuousToL2 hG _)).ae_eq
    (coeFn_canonicalContinuousToL2 hG _)

omit [IsScalarTower ℚ K A] in
/-- Forms of trivial positive real character are invariant under the positive real scalars. -/
theorem automorphicCharacterForms_one_realScalar (φ : Forms₁) (t : ℝ) (ht : 0 < t)
    (p : D.AdelicPoints) : φ.1.1 (p.1 * D.realScalar t ht.ne', p.2) = φ.1.1 p := by
  have h := D.automorphicPositiveRealScalar_apply C 1 φ ⟨Units.mk0 t ht.ne', ht⟩ p
  rw [MonoidHom.one_apply, Units.val_one, one_mul] at h
  exact h

/-- **Forms of trivial positive real character as square-integrable cusp forms** on the
canonical quotient `A_G GG(ℚ) \ GG(𝔸)`. -/
def cuspidalFormL2Functions :
    Forms₁ →ₗ[ℂ] QuotientCuspidalFormL2Functions ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
      μ₀ hμ₀ where
  toFun φ := ⟨D.canonicalQuotientFunction C hD φ.1.2
      (D.automorphicCharacterForms_one_realScalar C φ),
    D.canonicalQuotientFunction_mem_cuspidalFormL2 C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
      _ _⟩
  map_add' φ ψ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    rfl
  map_smul' c φ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    rfl

theorem cuspidalFormL2Functions_apply (φ : Forms₁) (g : AdelicGroupPoints ℚ GG) :
    (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val
        (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ GG) g) =
      φ.1.1 (D.adelicPointsContinuousEquiv g) :=
  rfl

theorem cuspidalFormL2Functions_injective :
    Function.Injective
      (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂) := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have := congrArg (fun q : QuotientCuspidalFormL2Functions ℚ GG Kinf rho hsmooth hcalc hPD hG
      hrho hK hN μ₀ hμ₀ =>
    q.val (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ GG)
      (D.adelicPointsContinuousEquiv.symm p))) h
  simpa only [cuspidalFormL2Functions_apply, ContinuousMulEquiv.apply_symm_apply] using this


include hle₁ in
/-- Every square-integrable cusp form on the canonical quotient comes from a Harris automorphic
form of trivial positive real character. -/
theorem cuspidalFormL2Functions_surjective :
    Function.Surjective
      (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂) := by
  intro F
  obtain ⟨⟨phi, hphi⟩, -⟩ := (mem_quotientCuspidalFormL2Subrepresentation ℚ GG Kinf rho hsmooth
    hcalc hPD hG hrho hK hN μ₀ hμ₀ F.val).mp F.2
  set φ : AdelicGroupPoints ℚ GG → ℂ :=
    fun x => F.val (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ GG) x) with hφdef
  have hA : IsLeftInvariantUnder ℚ GG (canonicalRationalSubgroup ℚ GG) φ := fun c hc g =>
    congrArg F.val (LeftCosetSpace.mk_subgroup_mul _ ⟨c, hc⟩ g)
  have he : evaluate ℚ GG phi.1.val = φ := by
    funext x
    exact congrArg (fun v : ContinuousRationalFunctions ℚ GG => v.val.val x) hphi
  have h := (isAutomorphicFunctionOn_evaluate_iff ℚ GG hsmooth hcalc rho Kinf phi.1).mpr
    ((mem_adelicCuspidalSubrepresentation ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
      phi.1).mp phi.2).1
  rw [he] at h
  have hF := D.adelicFunctionEquiv_mem_automorphicForms_of_le C hD hsmooth hcalc
    hle₁ hA h.2.1 h.2.2.1 h.2.2.2.1
  have hinv : ∀ (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints),
      D.adelicFunctionEquiv φ (p.1 * D.realScalar t ht.ne', p.2) = D.adelicFunctionEquiv φ p := by
    intro t ht p
    have hp : (p.1 * D.realScalar t ht.ne', p.2) = (D.realScalar t ht.ne', 1) * p :=
      Prod.ext ((D.rationalInvolution.baseChange ℝ).scalarSimilitude_commute
        (Units.mk0 t ht.ne') p.1).eq.symm (one_mul _).symm
    rw [hp, adelicFunctionEquiv_apply, adelicFunctionEquiv_apply, _root_.map_mul]
    exact hA _ (Subgroup.mem_sup_left
      (D.adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup hD t ht)) _
  refine ⟨⟨⟨D.adelicFunctionEquiv φ, hF⟩, ?_⟩, ?_⟩
  · rw [Langlands.Archimedean.mem_characterVectors]
    intro r
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    apply Subtype.ext
    funext p
    change (D.realTranslation (KottwitzReal.scalarPoint D.rationalInvolution r.1)
      (D.automorphicToSmooth C ⟨_, hF⟩)).1 p = _
    rw [realTranslation_apply_coe]
    have hr0 : (0 : ℝ) < ((r : ℝˣ) : ℝ) := r.2
    have hr : KottwitzReal.scalarPoint D.rationalInvolution r.1 = D.realScalar _ hr0.ne' := by
      rw [realScalar, show Units.mk0 ((r : ℝˣ) : ℝ) hr0.ne' = r.1 from Units.ext rfl]
      rfl
    rw [hr]
    exact hinv _ hr0 p
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    rw [cuspidalFormL2Functions_apply]
    change D.adelicFunctionEquiv φ (D.adelicPointsContinuousEquiv g) = _
    rw [adelicFunctionEquiv_apply, ContinuousMulEquiv.symm_apply_apply]


/-- **Forms of trivial positive real character are the square-integrable cusp forms** on the
canonical quotient `A_G GG(ℚ) \ GG(𝔸)`. -/
def cuspidalFormL2Equiv :
    Forms₁ ≃ₗ[ℂ] QuotientCuspidalFormL2Functions ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
      μ₀ hμ₀ :=
  LinearEquiv.ofBijective (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂)
    ⟨D.cuspidalFormL2Functions_injective C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂,
      D.cuspidalFormL2Functions_surjective C hD hsmooth hcalc rho hPD hG hrho hN hK hle₁ hle₂⟩

@[simp] theorem cuspidalFormL2Equiv_apply (φ : Forms₁) :
    D.cuspidalFormL2Equiv C hD hsmooth hcalc rho hPD hG hrho hN hK hle₁ hle₂ φ =
      D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ :=
  rfl

/-- The map to square-integrable cusp forms intertwines the finite adelic actions. -/
theorem cuspidalFormL2Functions_finiteAction (g : D.rationalInvolution.FiniteAdelicPoints)
    (φ : Forms₁) :
    D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
        (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1 g φ) =
      quotientCuspidalFormL2FiniteRightAction ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
        μ₀ hμ₀ (D.finiteAdelicPointsContinuousEquiv.symm g)
        (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ q
  change _ = (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val
    (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup ℚ GG)
      (AdelicGroupPoints.ofFinite ℚ GG (D.finiteAdelicPointsContinuousEquiv.symm g))
      (LeftCosetSpace.mk _ x))
  rw [LeftCosetSpace.rightTranslate_mk, cuspidalFormL2Functions_apply,
    cuspidalFormL2Functions_apply, _root_.map_mul, adelicPointsContinuousEquiv_ofFinite,
    ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- **The map `Φ`** from forms of trivial positive real character to `L²([GG])` for the
canonical measure. -/
def cuspidalL2Map : Forms₁ →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ₀ :=
  (quotientCuspidalFormL2ToLp ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN μ₀
    hμ₀).toLinearMap ∘ₗ D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂

theorem cuspidalL2Map_injective :
    Function.Injective (D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂) :=
  (canonicalCuspidalFormL2ToLp_injective ℚ GG centralSplitTorusCharacter Kinf rho hsmooth hcalc
    hPD hG hrho hK hN).comp (D.cuspidalFormL2Functions_injective C hD hsmooth hcalc rho hPD hG
      hrho hN hK hle₂)

/-- The class of `Φ φ` is the class of the continuous function on the canonical quotient. -/
theorem coeFn_cuspidalL2Map (φ : Forms₁) :
    D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ =ᵐ[μ₀]
      ((D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val :
        CanonicalQuotient ℚ GG → ℂ) :=
  coeFn_quotientCuspidalFormL2ToLp ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN μ₀ hμ₀ _

include hle₁ in
/-- **The range of `Φ`** is the image of the square-integrable cusp forms in `L²([GG])`. -/
theorem mem_range_cuspidalL2Map_iff (v : MeasureTheory.Lp ℂ 2 μ₀) :
    v ∈ LinearMap.range (D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂) ↔
      v ∈ canonicalCuspidalFormL2Image ℚ GG centralSplitTorusCharacter Kinf rho hsmooth hcalc
        hPD hG hrho hK hN := by
  change _ ↔ v ∈ quotientCuspidalFormL2Image ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN
    μ₀ hμ₀
  rw [mem_quotientCuspidalFormL2Image, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨F, rfl⟩
    obtain ⟨φ, rfl⟩ := D.cuspidalFormL2Functions_surjective C hD hsmooth hcalc rho hPD hG hrho hN hK
      hle₁ hle₂ F
    exact ⟨φ, rfl⟩

/-- `Φ` intertwines the finite adelic actions. -/
theorem cuspidalL2Map_finiteAction (g : D.rationalInvolution.FiniteAdelicPoints) (φ : Forms₁) :
    D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
        (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1 g φ) =
      rationalQuotientL2FiniteRightAction ℚ GG μ₀ hμ₀ (D.finiteAdelicPointsContinuousEquiv.symm g)
        (D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ) := by
  change quotientCuspidalFormL2ToLp ℚ GG Kinf rho hsmooth hcalc hPD hG hrho hK hN μ₀ hμ₀
    (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
      (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1 g φ)) = _
  rw [cuspidalFormL2Functions_finiteAction]
  exact Representation.IntertwiningMap.isIntertwining _ _ _ _ _


/-- The map to square-integrable cusp forms intertwines `K_∞` with right translation by its
image in the infinite adelic points. -/
theorem cuspidalFormL2Functions_kAction (k : D.archimedeanCentralizer C) (φ : Forms₁) :
    (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
        (D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) 1
          (D.positiveRealScalarStabilizer_commute C) k φ)).val =
      (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val.comp
        (LeftCosetSpace.rightTranslateHomeomorph (canonicalRationalSubgroup ℚ GG)
          (AdelicGroupPoints.ofInfinite ℚ GG (D.infiniteAdelicPointsContinuousEquiv.symm k))) := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ q
  change _ = (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val
    (LeftCosetSpace.mk (canonicalRationalSubgroup ℚ GG)
      (x * AdelicGroupPoints.ofInfinite ℚ GG (D.infiniteAdelicPointsContinuousEquiv.symm k)))
  rw [cuspidalFormL2Functions_apply, cuspidalFormL2Functions_apply, _root_.map_mul,
    adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
  change (D.realTranslation (k : D.rationalInvolution.Points ℝ) (D.automorphicToSmooth C φ.1) :
    D.AdelicPoints → ℂ) _ = _
  rw [realTranslation_apply_coe]
  exact congrArg φ.1.1 (Prod.ext rfl (mul_one _).symm)

/-- On the compact canonical quotient, `Φ φ` is the `L²` class of the continuous function. -/
theorem cuspidalL2Map_eq_canonicalContinuousToL2 [CompactSpace (CanonicalQuotient ℚ GG)]
    (φ : Forms₁) :
    D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ =
      canonicalContinuousToL2 hG
        (D.cuspidalFormL2Functions C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).val :=
  MeasureTheory.Lp.ext
    ((D.coeFn_cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ).trans
      (coeFn_canonicalContinuousToL2 hG _).symm)

/-- `Φ` intertwines `K_∞` with the right action on `L²([GG])`. -/
theorem cuspidalL2Map_kAction [CompactSpace (CanonicalQuotient ℚ GG)]
    (k : D.archimedeanCentralizer C) (φ : Forms₁) :
    D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂
        (D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) 1
          (D.positiveRealScalarStabilizer_commute C) k φ) =
      canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG
        (AdelicGroupPoints.ofInfinite ℚ GG (D.infiniteAdelicPointsContinuousEquiv.symm k))
        (D.cuspidalL2Map C hD hsmooth hcalc rho hPD hG hrho hN hK hle₂ φ) := by
  rw [cuspidalL2Map_eq_canonicalContinuousToL2, cuspidalL2Map_eq_canonicalContinuousToL2,
    cuspidalFormL2Functions_kAction, canonicalContinuousToL2_rightTranslate]

end CuspForm

end Langlands.Shimura.CentralSimpleUnitaryData
