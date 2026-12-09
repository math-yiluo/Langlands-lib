import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCoordinates
import Langlands.AlgebraicGeometry.SmoothReducedBase
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageUnit

/-! # The direct image of the twists of complex projective space over a reduced base is free -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open TopologicalSpace SheafOfModules
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

section Instances

variable (n : ℕ) (Y : Over (Spec (.of ℂ)))

instance isReduced_complexProjectiveSpace [IsReduced Y.left] :
    IsReduced (complexProjectiveSpace n Y).left :=
  Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced
    (projectiveSpaceOver n Y.left ↘ Y.left)

instance locallyOfFiniteType_complexProjectiveSpace [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (complexProjectiveSpace n Y).hom :=
  inferInstanceAs (LocallyOfFiniteType ((projectiveSpaceOver n Y.left ↘ Y.left) ≫ Y.hom))

end Instances

section Values

variable {n : ℕ} (Y : Over (Spec (.of ℂ)))

/-- The constant function `μ` takes the value `μ` at every complex point. -/
theorem complexLocalValue_constants (μ : ℂ) (y : complexPoints Y) :
    complexLocalValue Y ⊤ (constants Y μ) y = μ := by
  rw [complexLocalValue_eq_appLE _ _ (by simp), appLE_top_top]
  have h := congrArg (fun f : Spec (.of ℂ) ⟶ Spec (.of ℂ) ↦ f.appTop (scalarsToΓ μ))
    (pointLeft_comp_hom Y y)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  change (Scheme.ΓSpecIso (.of ℂ)).hom ((pointLeft y).appTop (Y.hom.appTop (scalarsToΓ μ))) = μ
  rw [h]
  simp

theorem complexLocalValue_constants_res (μ : ℂ) {U : Y.left.Opens} {y : complexPoints Y}
    (hy : y ∈ complexZariskiOpen Y U) :
    complexLocalValue Y U (Y.left.presheaf.map (homOfLE le_top).op (constants Y μ)) y = μ := by
  rw [complexLocalValue_res le_top _ hy, complexLocalValue_constants]

/-- Pulling a regular function back along the constant section with homogeneous coordinates
`w` evaluates it at the chart points `[w]`. -/
theorem complexLocalValue_constantSection_appLE (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) {O : (complexProjectiveSpace n Y).left.Opens} {U : Y.left.Opens}
    (h : U ≤ (constantSection Y i w hw).left ⁻¹ᵁ O) (r : Γ((complexProjectiveSpace n Y).left, O))
    {y : complexPoints Y} (hy : y ∈ complexZariskiOpen Y U) :
    complexLocalValue Y U ((constantSection Y i w hw).left.appLE O U h r) y =
      complexLocalValue _ O r (chartPoint Y i y w hw) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, complexLocalValue_res h _ hy,
    ← complexLocalValue_map, constantSection_apply]

end Values

section Injective

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- On the reduced scheme `ℙⁿ_Y`, a section of the twist whose analytification vanishes is
zero. -/
theorem eq_zero_of_unit_twistX_eq_zero [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    {O : (complexProjectiveSpace n Y).left.Opens} (h : (twistX n D Y).val.obj (op O))
    (hh : ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app (op O) h =
      0) : h = 0 := by
  refine sheafOfModules_eq_zero_of_cover (twistX n D Y) (fun k ↦ O ⊓ chartOpenOver Y k)
    (fun k ↦ inf_le_left) (fun x hx ↦ ?_) h (fun k ↦ ?_)
  · have : toIntegral Y x ∈ (⨆ i, chartOpen n i) := by
      rw [iSup_chartOpen]
      trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp this
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hx, hk⟩
  · let b := LocalFrame.pullbackFrame (toIntegral Y) (chartFrame n D k)
    apply (LocalFrame.frameBasis b (inf_le_right : O ⊓ chartOpenOver Y k ≤ _)).repr.injective
    rw [map_zero]
    ext
    rw [Finsupp.zero_apply]
    apply complexAnalytification_injective_of_isReduced (complexProjectiveSpace n Y)
    rw [(complexAnalytification _ _).map_zero, ← LocalFrame.unit_frameBasis_repr]
    erw [PresheafOfModules.naturality_apply, hh]
    simp only [map_zero, Finsupp.zero_apply]

end Injective

section Combination

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- The projection `ℙⁿ_Y ⟶ Y` of schemes. -/
abbrev proj : (complexProjectiveSpace n Y).left ⟶ Y.left :=
  (complexProjectiveSpaceProjection n Y).left

theorem proj_preimage_le (U : Y.left.Opens) : proj n Y ⁻¹ᵁ U ≤ toIntegral Y ⁻¹ᵁ ⊤ := by
  simp

/-- The monomial section `X^α` over the preimage of an open of `Y`. -/
abbrev monomialOver (α : Exponent n D) (U : Y.left.Opens) :
    (twistX n D Y).val.obj (op (proj n Y ⁻¹ᵁ U)) :=
  (twistX n D Y).val.map (homOfLE (proj_preimage_le n Y U)).op (monomialX n D Y α)

/-- The algebraic section `∑_α c_α X^α` over the preimage of `U`, for regular functions `c_α`
on `U`. -/
def algCombination (U : Y.left.Opens) (c : Exponent n D → Γ(Y.left, U)) :
    (twistX n D Y).val.obj (op (proj n Y ⁻¹ᵁ U)) :=
  ∑ α, (show (complexProjectiveSpace n Y).left.ringCatSheaf.obj.obj (op (proj n Y ⁻¹ᵁ U)) from
    (proj n Y).app U (c α)) • monomialOver n D Y α U

/-- The complex points over the complex points of `U` are the complex points of the preimage
of `U`. -/
theorem preimageAn_le (U : Y.left.Opens) :
    preimageAn n Y (complexZariskiOpen Y U) ≤ complexZariskiOpen _ (proj n Y ⁻¹ᵁ U) :=
  leOfHom ((complexPointSchemePreimageIso (complexProjectiveSpaceProjection n Y)).inv.app U)

theorem unit_monomialOver (α : Exponent n D) (U : Y.left.Opens) :
    (twistAn n D Y).val.map
        (homOfLE (le_topAn n Y (complexZariskiOpen _ (proj n Y ⁻¹ᵁ U)))).op
        (monomialAn n D Y α) =
      ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (proj n Y ⁻¹ᵁ U))
        ((twistX n D Y).val.map (homOfLE (proj_preimage_le n Y U)).op (monomialX n D Y α)) :=
  (PresheafOfModules.naturality_apply
    ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val
    (homOfLE (proj_preimage_le n Y U)).op (monomialX n D Y α)).symm

theorem restrict_unit_monomialOver (α : Exponent n D) (U : Y.left.Opens) :
    (twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op
      (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (proj n Y ⁻¹ᵁ U)) (monomialOver n D Y α U)) =
      monomialOn n D Y α (preimageAn n Y (complexZariskiOpen Y U)) := by
  rw [← unit_monomialOver, ← PresheafOfModules.map_comp_apply]
  rfl

theorem restrict_analytification_proj (U : Y.left.Opens) (a : Γ(Y.left, U)) :
    (complexHolomorphicRings _).obj.map (homOfLE (preimageAn_le n Y U)).op
        (complexAnalytification _ (proj n Y ⁻¹ᵁ U) ((proj n Y).app U a)) =
      complexHolomorphicSectionsPullback (complexProjectiveSpaceProjection n Y)
        (complexZariskiOpen Y U) (complexAnalytification Y U a) := by
  apply Subtype.ext
  funext x
  change complexLocalValue _ (proj n Y ⁻¹ᵁ U) ((proj n Y).app U a) x.1 =
    complexLocalValue Y U a (complexPointMap _ x.1)
  exact (complexLocalValue_map _ U a x.1).symm

/-- The analytification of `∑_α c_α X^α` is the holomorphic section `∑_α c_αᵃⁿ X^α`. -/
theorem restrict_unit_algCombination (U : Y.left.Opens) (c : Exponent n D → Γ(Y.left, U)) :
    (twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op
      (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (proj n Y ⁻¹ᵁ U)) (algCombination n D Y U c)) =
      monomialCombination n D Y (complexZariskiOpen Y U)
        (fun α ↦ complexAnalytification Y U (c α)) := by
  unfold algCombination monomialCombination
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul]
  erw [ModuleCat.restrictScalars.smul_def, PresheafOfModules.map_smul]
  rw [restrict_unit_monomialOver]
  congr 1
  exact restrict_analytification_proj n Y U (c α)

theorem algCombination_sub (U : Y.left.Opens) (c c' : Exponent n D → Γ(Y.left, U)) :
    algCombination n D Y U (c - c') = algCombination n D Y U c - algCombination n D Y U c' := by
  unfold algCombination
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.sub_apply, map_sub, sub_smul]

end Combination

section Coefficients

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

/-- The coordinate of a section of the twist in the algebraic frame `X i ^ D` over the chart of
`X i`. -/
def algCoord (i : Fin (n + 1)) {O : (complexProjectiveSpace n Y).left.Opens}
    (t : (twistX n D Y).val.obj (op O)) :
    Γ((complexProjectiveSpace n Y).left, O ⊓ chartOpenOver Y i) :=
  (LocalFrame.frameBasis (LocalFrame.pullbackFrame (toIntegral Y) (chartFrame n D i))
    (inf_le_right : O ⊓ chartOpenOver Y i ≤ _)).repr
    ((twistX n D Y).val.map (homOfLE inf_le_left).op t) ()

variable {n D Y}

/-- The holomorphic chart coordinate of the analytification of an algebraic section is the
value of its algebraic chart coordinate. -/
theorem coordFun_restrict_unit (i : Fin (n + 1)) {O : (complexProjectiveSpace n Y).left.Opens}
    (t : (twistX n D Y).val.obj (op O))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (hW : W ≤ complexZariskiOpen _ O) {P : complexPoints (complexProjectiveSpace n Y)}
    (hP : P ∈ W ⊓ chartOpenAn n Y i) :
    coordFun i (show (twistAn n D Y).val.obj (op W) from (twistAn n D Y).val.map (homOfLE hW).op
        (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
          (op O) t)) P =
      complexLocalValue _ (O ⊓ chartOpenOver Y i) (algCoord n D Y i t) P := by
  have hle : W ⊓ chartOpenAn n Y i ≤ complexZariskiOpen _ (O ⊓ chartOpenOver Y i) :=
    fun x hx ↦ ⟨hW hx.1, hx.2⟩
  rw [coordFun_eq_repr i _ (le_refl (W ⊓ chartOpenAn n Y i)) ⟨P, hP⟩]
  have h2 : (twistAn n D Y).val.map
      (homOfLE (complexZariskiOpen_mono _ (inf_le_left : O ⊓ chartOpenOver Y i ≤ O))).op
      (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op O) t) =
      ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (O ⊓ chartOpenOver Y i)) ((twistX n D Y).val.map (homOfLE inf_le_left).op t) :=
    (PresheafOfModules.naturality_apply
      ((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val
      (homOfLE (inf_le_left : O ⊓ chartOpenOver Y i ≤ O)).op t).symm
  have h1 : (twistAn n D Y).val.map
      (homOfLE ((le_refl (W ⊓ chartOpenAn n Y i)).trans inf_le_left)).op
      ((twistAn n D Y).val.map (homOfLE hW).op
        (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
          (op O) t)) =
      (twistAn n D Y).val.map (homOfLE hle).op
        (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
          (op (O ⊓ chartOpenOver Y i)) ((twistX n D Y).val.map (homOfLE inf_le_left).op t)) := by
    rw [← h2, ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    rfl
  rw [h1]
  have h3 := LocalFrame.frameBasis_repr_restrict (anFrame n D Y i)
    (complexZariskiOpen_mono _ (inf_le_right : O ⊓ chartOpenOver Y i ≤ _)) hle
    (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
      (op (O ⊓ chartOpenOver Y i)) ((twistX n D Y).val.map (homOfLE inf_le_left).op t)) ()
  erw [h3]
  have h4 := LocalFrame.unit_frameBasis_repr (R := complexProjectiveSpace n Y)
    (LocalFrame.pullbackFrame (toIntegral Y) (chartFrame n D i))
    (inf_le_right : O ⊓ chartOpenOver Y i ≤ _)
    ((twistX n D Y).val.map (homOfLE inf_le_left).op t) ()
  erw [h4]
  rfl

variable (n Y) in
/-- A constant section of `ℙⁿ_Y ⟶ Y` maps `U` into the chart of `X i` over `U`. -/
theorem le_constantSection_preimage (U : Y.left.Opens) (i : Fin (n + 1))
    (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0) :
    U ≤ (constantSection Y i w hw).left ⁻¹ᵁ (proj n Y ⁻¹ᵁ U ⊓ chartOpenOver Y i) := by
  have h1 : (constantSection Y i w hw).left ≫ proj n Y = 𝟙 _ := chartMap_fst _ _ _
  have h2 := chartMap_preimage i (𝟙 Y.left) ((constants Y).comp (chartEval i w (Ne.isUnit hw)))
  intro x hx
  refine ⟨?_, ?_⟩
  · have h3 : ((constantSection Y i w hw).left ≫ proj n Y) ⁻¹ᵁ U = U := by
      rw [h1]
      rfl
    rw [← h3] at hx
    exact hx
  · have h4 : x ∈ (⊤ : Y.left.Opens) := trivial
    rw [← h2] at h4
    exact h4

theorem complexAnalytification_apply {U : Y.left.Opens} (a : Γ(Y.left, U))
    (y : complexZariskiOpen Y U) :
    (complexAnalytification Y U a).1 y = complexLocalValue Y U a y.1 :=
  rfl

/-- The grid point `(1, t)` in homogeneous coordinates. -/
abbrev gridW (τ : Fin n → Fin (D + 1)) : Fin (n + 1) → ℂ :=
  Fin.insertNth 0 (1 : ℂ) (gridPoint τ)

theorem gridW_zero (τ : Fin n → Fin (D + 1)) : gridW τ 0 ≠ 0 := by
  simp [gridW]

variable (n D Y) in
/-- The holomorphic coefficients of the analytification of an algebraic section of the twist
over `ℙⁿ_U` are analytifications of regular functions on `U`: each coefficient is a fixed
linear combination of the chart coordinate at the constant sections through the grid points. -/
theorem exists_algCoefficients (U : Y.left.Opens)
    (t : (twistX n D Y).val.obj (op (proj n Y ⁻¹ᵁ U)))
    (a : Exponent n D → complexHolomorphicSections Y (complexZariskiOpen Y U))
    (ha : (twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op
      (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
        (op (proj n Y ⁻¹ᵁ U)) t) = monomialCombination n D Y (complexZariskiOpen Y U) a) :
    ∃ g : Exponent n D → Γ(Y.left, U), ∀ α, complexAnalytification Y U (g α) = a α := by
  obtain ⟨μ, hμ⟩ := exists_coeff_eq_sum_gridPoint (n := n) (D := D)
  refine ⟨fun α ↦ ∑ τ, Y.left.presheaf.map (homOfLE le_top).op (constants Y (μ α τ)) *
    (constantSection Y 0 (gridW τ) (gridW_zero τ)).left.appLE
      (proj n Y ⁻¹ᵁ U ⊓ chartOpenOver Y 0) U
      (le_constantSection_preimage n Y U 0 _ (gridW_zero τ)) (algCoord n D Y 0 t),
    fun α ↦ ?_⟩
  apply Subtype.ext
  funext y
  obtain ⟨y, hy⟩ := y
  simp only [map_sum, map_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    MulMemClass.coe_mul, Pi.mul_apply, complexAnalytification_apply]
  rw [hμ (fun β ↦ (a β).1 ⟨y, hy⟩) α]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [complexLocalValue_constants_res Y _ hy,
    complexLocalValue_constantSection_appLE Y 0 _ (gridW_zero τ) _ _ hy]
  congr 1
  have hP : fibrePoint Y 0 y (gridPoint τ) ∈
      preimageAn n Y (complexZariskiOpen Y U) ⊓ chartOpenAn n Y 0 :=
    ⟨(chartPoint_mem_preimageAn 0 _).2 hy, chartPoint_mem Y 0 y _ _⟩
  have h1 := coordFun_restrict_unit 0 t (preimageAn_le n Y U) hP
  rw [ha, coordFun_monomialCombination_fibrePoint _ a hy] at h1
  exact h1.symm

end Coefficients

section Bijective

variable (n D : ℕ) (Y : Over (Spec (.of ℂ)))

theorem preimageAn_ge (U : Y.left.Opens) :
    complexZariskiOpen _ (proj n Y ⁻¹ᵁ U) ≤ preimageAn n Y (complexZariskiOpen Y U) :=
  leOfHom ((complexPointSchemePreimageIso (complexProjectiveSpaceProjection n Y)).hom.app U)

theorem restrict_preimageAn_injective (U : Y.left.Opens) :
    Function.Injective ((twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op) := by
  have key : ∀ z, (twistAn n D Y).val.map (homOfLE (preimageAn_ge n Y U)).op
      ((twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op z) = z := by
    intro z
    rw [← PresheafOfModules.map_comp_apply,
      show (homOfLE (preimageAn_le n Y U)).op ≫ (homOfLE (preimageAn_ge n Y U)).op = 𝟙 _
        from rfl, PresheafOfModules.map_id]
    rfl
  intro x x' h
  rw [← key x, ← key x', h]

/-- Over a reduced base, every algebraic section of the twist over `ℙⁿ_U` is uniquely of the
form `∑_α c_α X^α` with regular functions `c_α` on `U`. -/
theorem algCombination_bijective [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (U : Y.left.Opens) : Function.Bijective (algCombination n D Y U) := by
  refine ⟨fun c c' h ↦ ?_, fun t ↦ ?_⟩
  · have h0 : algCombination n D Y U (c - c') = 0 := by
      rw [algCombination_sub, h, sub_self]
    have h1 := restrict_unit_algCombination n D Y U (c - c')
    rw [h0, map_zero, map_zero] at h1
    have h2 := eq_zero_of_monomialCombination_eq_zero _ _ h1.symm
    funext α
    rw [← sub_eq_zero]
    apply complexAnalytification_injective_of_isReduced Y U
    rw [map_zero]
    exact congrFun h2 α
  · obtain ⟨a, ha⟩ := exists_eq_monomialCombination (complexZariskiOpen Y U)
      ((twistAn n D Y).val.map (homOfLE (preimageAn_le n Y U)).op
        (((complexModuleAnalytificationAdjunction _).unit.app (twistX n D Y)).val.app
          (op (proj n Y ⁻¹ᵁ U)) t))
    obtain ⟨g, hg⟩ := exists_algCoefficients n D Y U t a ha
    refine ⟨g, ?_⟩
    rw [← sub_eq_zero]
    refine (neg_eq_zero.mp ?_)
    rw [neg_sub]
    apply eq_zero_of_unit_twistX_eq_zero n D Y
    apply restrict_preimageAn_injective n D Y U
    rw [map_sub, map_sub, map_zero, ha, restrict_unit_algCombination]
    have : (fun α ↦ complexAnalytification Y U (g α)) = a := funext hg
    rw [this, sub_self]

end Bijective

end Langlands.Cohomology.ArtinComparison.TwistFrames
