import Langlands.Shimura.PEL.HarrisTaylorCMBettiComponentPatches
import Langlands.Sheaf.Equivariant.LocallyConstantDescent
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Topology.Sheaves.Functors

/-! # Sections of the Harris CM Betti local system in the component charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Sheaf.Equivariant.LocallyConstantDescent

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished
local notation "X" => Gℝ ⧸ harrisKInfinity n (E →+* ℝ) C.distinguished
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "Z" => cmHarrisComplexPoints D C U
local notation "π" => cmHarrisComplexProjection D C U
local notation "ι" => D.rationalInvolution.finiteAdelicDiagonal

/-- The coefficient representation over `K`, read on a lattice element by its unique
rational lift. -/
def cmHarrisComponentRationalRep (t : Gℝ) (g : Gf) :
    Representation K (cmHarrisComponentLattice D C U t g) W :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((cmHarrisRationalAction D ρ).comp ((cmHarrisRationalComponentGroup D U g).subtype.comp
      (cmHarrisRationalComponentEquiv D C U t g).symm.toMonoidHom))

@[simp]
theorem cmHarrisComponentRationalRep_apply (t : Gℝ) (g : Gf)
    (γ : cmHarrisRationalComponentGroup D U g) (w : W) :
    cmHarrisComponentRationalRep D C ρ U t g (cmHarrisRationalComponentEquiv D C U t g γ) w =
      cmHarrisRationalAction D ρ γ.val w := by
  change cmHarrisRationalAction D ρ ((cmHarrisRationalComponentEquiv D C U t g).symm
    (cmHarrisRationalComponentEquiv D C U t g γ)).val w = cmHarrisRationalAction D ρ γ.val w
  rw [MulEquiv.symm_apply_apply]

section ComplexCoefficients

variable [Algebra K ℂ]

/-- Transport to norm-one coefficients is the real coefficient action of `t⁻¹`. -/
def cmHarrisComponentCoefficientConjugation (t : Gℝ) :
    (ℂ ⊗[K] W) ≃ₗ[ℂ] (ℂ ⊗[K] W) :=
  ρ.act ℂ (cmHarrisRealCoefficientMap D C t⁻¹)

/-- Conjugation intertwines scalar extension of the rational action with the
specified complex action on the actual lattice. -/
theorem cmHarrisComponentCoefficientConjugation_tmul (t : Gℝ) (g : Gf)
    (δ : cmHarrisComponentLattice D C U t g) (z : ℂ) (w : W) :
    (cmHarrisComponentCoefficient D C ρ U t g).ρ δ
        (cmHarrisComponentCoefficientConjugation D C ρ t (z ⊗ₜ[K] w)) =
      cmHarrisComponentCoefficientConjugation D C ρ t
        (z ⊗ₜ[K] cmHarrisComponentRationalRep D C ρ U t g δ w) := by
  obtain ⟨γ, rfl⟩ := (cmHarrisRationalComponentEquiv D C U t g).surjective δ
  rw [cmHarrisComponentRationalRep_apply]
  change cmHarrisUnitaryCoefficientRep D C ρ (cmHarrisRealComponentMap D C U t g γ)
      (cmHarrisRealCoefficientRep D C ρ t⁻¹ (z ⊗ₜ[K] w)) =
    cmHarrisRealCoefficientRep D C ρ t⁻¹ (z ⊗ₜ[K] cmHarrisRationalAction D ρ γ.val w)
  rw [cmHarrisUnitaryCoefficientRep_conjugate, cmHarrisRealCoefficientRep_rational_tmul]

end ComplexCoefficients

/-- The orbit projection for the component on the actual norm-one domain. -/
def cmHarrisOrbitProjection (t : Gℝ) (g : Gf) :
    TopCat.of X₁ ⟶ TopCat.of (CMHarrisComponentQuotient D C U t g) :=
  TopCat.ofHom ⟨Quotient.mk'', continuous_quotient_mk'⟩

/-- The sheaf on the component quotient with coefficients from the rational lifts. -/
def cmHarrisComponentRationalSheaf (t : Gℝ) (g : Gf) :
    TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (CMHarrisComponentQuotient D C U t g)) :=
  orbitSheaf (cmHarrisOrbitProjection D C U t g) (cmHarrisComponentRationalRep D C ρ U t g)
    (fun δ _ => Quotient.sound (MulAction.orbitRel_apply.mpr ⟨δ, rfl⟩))

variable (S : CMHarrisCompactComponents D C U)

/-- The component inclusion obtained from the supplied homeomorphism. -/
def cmHarrisComponentSummandChart (a : S.index) :
    TopCat.of (CMHarrisComponentQuotient D C U (S.archimedean a) (S.finiteAdelic a)) ⟶ Z :=
  TopCat.ofHom ⟨fun q => S.chart ⟨a, q⟩, S.chart.continuous.comp continuous_sigmaMk⟩

omit [IsScalarTower E F A] in
/-- The chart maps identify the components with open subspaces. -/
theorem isOpenEmbedding_cmHarrisComponentSummandChart (a : S.index) :
    IsOpenEmbedding (cmHarrisComponentSummandChart D C U S a) :=
  S.chart.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk

omit [IsScalarTower E F A] in
@[simp]
theorem cmHarrisComponentSummandChart_mk (a : S.index) (y : X₁) :
    cmHarrisComponentSummandChart D C U S a (Quotient.mk'' y) =
      cmHarrisComponentPoint D C U (S.archimedean a) (S.finiteAdelic a) y :=
  S.chart_apply a (Quotient.mk'' y)

/-- The covering map of a component, followed by its chart inclusion. -/
def cmHarrisComponentCover (a : S.index) : TopCat.of X₁ ⟶ Z :=
  cmHarrisOrbitProjection D C U (S.archimedean a) (S.finiteAdelic a) ≫
    cmHarrisComponentSummandChart D C U S a

private abbrev ChartSections (V : Set Z) (a : S.index) :=
  orbitSections (cmHarrisComponentCover D C U S a)
    (cmHarrisComponentRationalRep D C ρ U (S.archimedean a) (S.finiteAdelic a)) V

private def slicePoint (V : Set Z) (a : S.index)
    (x : (cmHarrisComponentCover D C U S a) ⁻¹' V) : π ⁻¹' V :=
  ⟨(S.archimedean a • harrisUnitaryDomainInclusion x.val, S.finiteAdelic a),
    by
      have hx := x.property
      change cmHarrisComponentSummandChart D C U S a (Quotient.mk'' x.val) ∈ V at hx
      rw [cmHarrisComponentSummandChart_mk] at hx
      exact hx⟩

omit [IsScalarTower E F A] in
private theorem continuous_slicePoint (V : Set Z) (a : S.index) :
    Continuous (slicePoint D C U S V a) :=
  ((continuous_harrisUnitaryDomainInclusion.comp continuous_subtype_val).const_smul
    (S.archimedean a) |>.prodMk continuous_const).subtype_mk _

private def restrictToCharts (V : Set Z) : cmHarrisLocalSections D C ρ U V →ₗ[K]
    (∀ a, ChartSections D C ρ U S V a) where
  toFun f a := by
    refine ⟨f.val ∘ slicePoint D C U S V a,
      f.property.1.comp_continuous (continuous_slicePoint D C U S V a), ?_⟩
    intro δ x y hy
    obtain ⟨γ, rfl⟩ :=
      (cmHarrisRationalComponentEquiv D C U (S.archimedean a) (S.finiteAdelic a)).surjective δ
    rw [cmHarrisComponentRationalRep_apply]
    let l := (S.finiteAdelic a)⁻¹ * ι γ.val * S.finiteAdelic a
    have hl := ((mem_cmHarrisRationalComponentGroup D U (S.finiteAdelic a) γ.val).mp γ.property).1
    apply f.property.2 _ _ γ.val l⁻¹ (Subgroup.inv_mem _ hl)
    · change S.archimedean a • (harrisUnitaryDomainInclusion y.val : X) =
        C.rationalMap γ.val • (S.archimedean a • harrisUnitaryDomainInclusion x.val)
      change y.val =
        cmHarrisRealComponentMap D C U (S.archimedean a) (S.finiteAdelic a) γ • x.val at hy
      rw [hy, harrisUnitaryDomainInclusion_smul, cmHarrisRealComponentMap_inclusion,
        ← mul_smul, ← mul_smul]
      congr 1
      group
    · change S.finiteAdelic a = ι γ.val * S.finiteAdelic a * l⁻¹
      dsimp [l]
      group
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A representative of a point in the product presentation in one of the translated patches. -/
private structure InPatch (V : Set Z) (x : π ⁻¹' V) where
  index : S.index
  coord : (cmHarrisComponentCover D C U S index) ⁻¹' V
  label : Γ
  level : Kf
  eq_point : cmHarrisComponentPatch D C U (S.archimedean index) (S.finiteAdelic index) label
    (coord.val, level) = x.val

omit [IsScalarTower E F A] in
private theorem exists_inPatch (V : Set Z) (x : π ⁻¹' V) : Nonempty (InPatch D C U S V x) := by
  obtain ⟨⟨a, q⟩, hq⟩ := S.chart.surjective (π x.val)
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
  have hy : cmHarrisComponentPoint D C U (S.archimedean a) (S.finiteAdelic a) y = π x.val :=
    (cmHarrisComponentSummandChart_mk D C U S a y).symm.trans hq
  obtain ⟨γ, k, hk⟩ :=
    exists_cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) y x.val hy
  have hyV : (cmHarrisComponentCover D C U S a) y ∈ V := by
    change S.chart ⟨a, Quotient.mk'' y⟩ ∈ V
    rw [hq]
    exact x.property
  exact ⟨⟨a, ⟨y, hyV⟩, γ, k, hk⟩⟩

variable {V : Set (cmHarrisComplexPoints D C U)}

omit [IsScalarTower E F A] in
private theorem index_eq_of_patch_eq (a b : S.index) (γ δ : Γ) (x y : X₁ × Kf)
    (h : cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) γ x =
      cmHarrisComponentPatch D C U (S.archimedean b) (S.finiteAdelic b) δ y) : a = b := by
  have e := congrArg π h
  simp only [cmHarrisComplexProjection_componentPatch] at e
  have e' : S.chart ⟨a, Quotient.mk'' x.1⟩ = S.chart ⟨b, Quotient.mk'' y.1⟩ :=
    (cmHarrisComponentSummandChart_mk D C U S a x.1).trans
      (e.trans (cmHarrisComponentSummandChart_mk D C U S b y.1).symm)
  exact congrArg Sigma.fst (S.chart.injective e')

private theorem value_eq_of_patch_eq (f : ∀ a, ChartSections D C ρ U S V a)
    {a b : S.index} (x : (cmHarrisComponentCover D C U S a) ⁻¹' V)
    (y : (cmHarrisComponentCover D C U S b) ⁻¹' V) (γ δ : Γ) (k l : Kf)
    (h : cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) γ (x.val, k) =
      cmHarrisComponentPatch D C U (S.archimedean b) (S.finiteAdelic b) δ (y.val, l)) :
    cmHarrisRationalAction D ρ γ ((f a).val x) = cmHarrisRationalAction D ρ δ ((f b).val y) := by
  obtain rfl := index_eq_of_patch_eq D C U S a b γ δ _ _ h
  obtain ⟨η, hη, hy⟩ :=
    cmHarrisComponentPatch_overlap D C U (S.archimedean a) (S.finiteAdelic a) γ δ _ _ h
  have eq := (f a).property.2
    (cmHarrisRationalComponentEquiv D C U (S.archimedean a) (S.finiteAdelic a) η) x y hy
  rw [cmHarrisComponentRationalRep_apply] at eq
  rw [eq, hη, ← LinearEquiv.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

private def glueValue (f : ∀ a, ChartSections D C ρ U S V a) (x : π ⁻¹' V) : W :=
  let u := (exists_inPatch D C U S V x).some
  cmHarrisRationalAction D ρ u.label ((f u.index).val u.coord)

private theorem glueValue_eq (f : ∀ a, ChartSections D C ρ U S V a)
    (x : π ⁻¹' V) (u : InPatch D C U S V x) :
    glueValue D C ρ U S f x = cmHarrisRationalAction D ρ u.label ((f u.index).val u.coord) := by
  let v := (exists_inPatch D C U S V x).some
  exact value_eq_of_patch_eq D C ρ U S f v.coord u.coord v.label u.label v.level u.level
    (v.eq_point.trans u.eq_point.symm)

private def patchOnOpen (a : S.index) (γ : Γ)
    (x : (cmHarrisComponentCover D C U S a) ⁻¹' V × Kf) : π ⁻¹' V :=
  ⟨cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) γ (x.1.val, x.2), by
    change π (cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) γ
      (x.1.val, x.2)) ∈ V
    rw [cmHarrisComplexProjection_componentPatch, ← cmHarrisComponentSummandChart_mk D C U S a]
    exact x.1.property⟩

omit [IsScalarTower E F A] in
private theorem isOpenMap_patchOnOpen (hV : IsOpen V) (a : S.index) (γ : Γ) :
    IsOpenMap (patchOnOpen D C U S (V := V) a γ) := by
  have ha : IsOpen ((cmHarrisComponentCover D C U S a) ⁻¹' V : Set X₁) :=
    hV.preimage (cmHarrisComponentCover D C U S a).hom.continuous
  exact ((isOpenMap_cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) γ).comp
    (ha.isOpenMap_subtype_val.prodMap IsOpenMap.id)).subtype_mk _

private theorem glueValue_isLocallyConstant (hV : IsOpen V)
    (f : ∀ a, ChartSections D C ρ U S V a) : IsLocallyConstant (glueValue D C ρ U S f) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let u := (exists_inPatch D C U S V x).some
  obtain ⟨O, hO, hxu, hval⟩ := (f u.index).property.1.exists_open u.coord
  let j := patchOnOpen D C U S (V := V) u.index u.label
  refine ⟨j '' (O ×ˢ Set.univ), isOpenMap_patchOnOpen D C U S hV _ _ _
    (hO.prod isOpen_univ), ⟨(u.coord, u.level), ⟨hxu, Set.mem_univ _⟩,
      Subtype.ext u.eq_point⟩, ?_⟩
  rintro z ⟨⟨y, k⟩, hy, rfl⟩
  have he := glueValue_eq D C ρ U S f (j (y, k)) ⟨u.index, y, u.label, k, rfl⟩
  exact he.trans ((congrArg (cmHarrisRationalAction D ρ u.label) (hval y hy.1)).trans
    (glueValue_eq D C ρ U S f x u).symm)

private def glueCharts (hV : IsOpen V) (f : ∀ a, ChartSections D C ρ U S V a) :
    cmHarrisLocalSections D C ρ U V := by
  refine ⟨glueValue D C ρ U S f, glueValue_isLocallyConstant D C ρ U S hV f, ?_⟩
  intro x y γ k hk hreal hfinite
  let u := (exists_inPatch D C U S V x).some
  have he : cmHarrisComponentPatch D C U (S.archimedean u.index) (S.finiteAdelic u.index)
      (γ * u.label) (u.coord.val, u.level * ⟨k, hk⟩) = y.val := by
    refine (cmHarrisComponentPatch_translate D C U (S.archimedean u.index)
      (S.finiteAdelic u.index) u.label γ (u.coord.val, u.level) ⟨k, hk⟩).trans ?_
    rw [u.eq_point]
    exact Prod.ext hreal.symm hfinite.symm
  rw [glueValue_eq D C ρ U S f y ⟨u.index, u.coord, γ * u.label, u.level * ⟨k, hk⟩, he⟩,
    glueValue_eq D C ρ U S f x u, map_mul, LinearEquiv.mul_apply]

/-- Restricting to the actual slices identifies sections with the product of the
sections defined by the component lattices. -/
def cmHarrisComponentSectionsEquiv (V : Opens Z) :
    cmHarrisLocalSections D C ρ U (V : Set Z) ≃ₗ[K]
      (∀ a : S.index, ChartSections D C ρ U S (V : Set Z) a) := by
  apply LinearEquiv.ofBijective (restrictToCharts D C ρ U S (V : Set Z))
  constructor
  · intro f f' h
    apply Subtype.ext
    funext x
    let u := (exists_inPatch D C U S (V : Set Z) x).some
    have he (s : cmHarrisLocalSections D C ρ U (V : Set Z)) :
        s.val x = cmHarrisRationalAction D ρ u.label
          (s.val (slicePoint D C U S _ u.index u.coord)) := by
      apply s.property.2 _ _ u.label u.level.val u.level.property
      · exact (congrArg Prod.fst u.eq_point).symm
      · exact (congrArg Prod.snd u.eq_point).symm
    rw [he f, he f']
    exact congrArg (fun s : ∀ a, ChartSections D C ρ U S (V : Set Z) a =>
      cmHarrisRationalAction D ρ u.label ((s u.index).val u.coord)) h
  · intro f
    refine ⟨glueCharts D C ρ U S V.isOpen f, ?_⟩
    funext a
    apply Subtype.ext
    funext x
    change glueValue D C ρ U S f (slicePoint D C U S _ a x) = (f a).val x
    have he : cmHarrisComponentPatch D C U (S.archimedean a) (S.finiteAdelic a) 1 (x.val, 1) =
        (slicePoint D C U S _ a x).val := by
      simp [cmHarrisComponentPatch, slicePoint]
    simpa only [map_one, LinearEquiv.coe_one, _root_.id_eq] using
      glueValue_eq D C ρ U S f _ ⟨a, x, 1, 1, he⟩

/-- The descended coefficient sheaf on a component, considered on the full complex level. -/
def cmHarrisComponentSheafOnLevel (a : S.index) : TopCat.Sheaf (ModuleCat.{0} K) Z :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (cmHarrisComponentSummandChart D C U S a)).obj
    (cmHarrisComponentRationalSheaf D C ρ U (S.archimedean a) (S.finiteAdelic a))

private def componentSectionsFan :
    Fan (fun a : S.index => (cmHarrisComponentSheafOnLevel D C ρ U S a).obj) :=
  Fan.mk (cmHarrisLocalSystemPresheaf D C ρ U) fun a =>
    { app V := ModuleCat.ofHom ((LinearMap.proj a).comp
        (restrictToCharts D C ρ U S (V.unop : Set Z)))
      naturality _ _ _ := rfl }

private def componentSectionsFanIsLimit : IsLimit (componentSectionsFan D C ρ U S) := by
  refine evaluationJointlyReflectsLimits _ fun V => ?_
  apply (Fan.isLimitMapConeEquiv ((evaluation _ _).obj V)
    _ (componentSectionsFan D C ρ U S)).2
  refine IsLimit.ofIsoLimit (ModuleCat.productConeIsLimit
    (fun a : S.index => (cmHarrisComponentSheafOnLevel D C ρ U S a).obj.obj V)) ?_
  refine Cone.ext ((cmHarrisComponentSectionsEquiv D C ρ U S V.unop).toModuleIso).symm ?_
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x a.as = (cmHarrisComponentSectionsEquiv D C ρ U S V.unop)
    ((cmHarrisComponentSectionsEquiv D C ρ U S V.unop).symm x) a.as
  rw [LinearEquiv.apply_symm_apply]

/-- The actual Betti sheaf is the product of the component coefficient sheaves
extended to the complex level by their chart inclusions. -/
def cmHarrisLocalSystemComponentIso :
    cmHarrisLocalSystem D C ρ U ≅ ∏ᶜ (cmHarrisComponentSheafOnLevel D C ρ U S) := by
  let J := Opens.grothendieckTopology Z
  let M := ModuleCat.{0} K
  let T := cmHarrisComponentSheafOnLevel D C ρ U S
  let c := (sheafToPresheaf J M).mapCone (limit.cone (Discrete.functor T))
  have hc : IsLimit c := isLimitOfPreserves (sheafToPresheaf J M) (limit.isLimit _)
  let h := (Fan.isLimitMapConeEquiv (sheafToPresheaf J M) T (limit.cone _)).1 hc
  let e := IsLimit.conePointUniqueUpToIso (componentSectionsFanIsLimit D C ρ U S) h
  exact (presheafToSheaf J M).mapIso e ≪≫ asIso ((sheafificationAdjunction J M).counit.app _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
