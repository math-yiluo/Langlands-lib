import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.Shimura.PEL.HarrisKottwitzRationalCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.Unitary.ComplexAffineMatrices
import Langlands.Shimura.Unitary.ComplexGroupSchemeSplitting
import Langlands.Shimura.Unitary.SplitSymmetricCondition

/-! # The rational centralizer of a regular Harris similitude -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory NumberField Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CentralSimple Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "b" => rationalComplexBaseMap
local notation "terminal" => 𝟙_ (Over (Spec (CommRingCat.of ℂ)))
local notation "testSpec" R:max => (algSpec (CommRingCat.of ℚ)).obj (op R)
local notation "complexTest" => (algSpec (CommRingCat.of ℂ)).obj (op (CommAlgCat.of ℂ ℂ))

private def complexAffineBaseIso : complexTest ≅ terminal := ringTestSelfIso ℂ

private theorem complexAffineBaseIso_hom_left :
    complexAffineBaseIso.hom.left = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl

private theorem rationalTest_hom : (testSpec (CommAlgCat.of ℚ ℂ)).hom = b := rfl

private def pullbackSection {S S' : Scheme} (f : S' ⟶ S) (L : GroupScheme S)
    (z : 𝟙_ (Over S) ⟶ L.X) : 𝟙_ (Over S') ⟶ ((GroupScheme.baseChange f).obj L).X :=
  (baseChangeBasePointsEquiv f L).symm (toUnit (Over.mk f) ≫ z)

private def pullbackSectionVia {S S' : Scheme} (f : S' ⟶ S) (L : GroupScheme S)
    {L' : GroupScheme S'} (e : L' ≅ (GroupScheme.baseChange f).obj L)
    (z : 𝟙_ (Over S) ⟶ L.X) : 𝟙_ (Over S') ⟶ L'.X :=
  pullbackSection f L z ≫ e.inv.hom.hom

private def pullbackProjection {S S' : Scheme} (f : S' ⟶ S) (L : GroupScheme S) :
    ((GroupScheme.baseChange f).obj L).X.left ⟶ L.X.left :=
  Limits.pullback.fst L.X.hom f

private theorem pullbackSectionVia_project_left {S S' : Scheme} (f : S' ⟶ S) (L : GroupScheme S)
    {L' : GroupScheme S'} (e : L' ≅ (GroupScheme.baseChange f).obj L)
    (z : 𝟙_ (Over S) ⟶ L.X) :
    (pullbackSectionVia f L e z).left ≫ (e.hom.hom.hom.left ≫ pullbackProjection f L) =
      (toUnit (Over.mk f) ≫ z).left := by
  have he : pullbackSectionVia f L e z ≫ e.hom.hom.hom = pullbackSection f L z := by
    rw [pullbackSectionVia, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]
  have hz : (baseChangeBasePointsEquiv f L (pullbackSection f L z)).left =
      (toUnit (Over.mk f) ≫ z).left :=
    congrArg (fun w : Over.mk f ⟶ L.X => w.left)
    ((baseChangeBasePointsEquiv f L).apply_symm_apply (toUnit (Over.mk f) ≫ z))
  calc
    _ = (pullbackSectionVia f L e z ≫ e.hom.hom.hom).left ≫ pullbackProjection f L :=
      (Category.assoc (pullbackSectionVia f L e z).left e.hom.hom.hom.left
        (pullbackProjection f L)).symm
    _ = (pullbackSection f L z).left ≫ pullbackProjection f L :=
      congrArg (fun w : 𝟙_ (Over S') ⟶ ((GroupScheme.baseChange f).obj L).X =>
        w.left ≫ pullbackProjection f L) he
    _ = _ := (baseChangeBasePointsEquiv_left f L (pullbackSection f L z)).symm.trans hz

private theorem pullbackSectionVia_project_iterated {S S' U V : Scheme} (f : S' ⟶ S)
    (L : GroupScheme S) {L' : GroupScheme S'} (e : L' ≅ (GroupScheme.baseChange f).obj L)
    (z : 𝟙_ (Over S) ⟶ L.X) (t : U ⟶ S') (p : L'.X.left ⟶ V) (q : V ⟶ L.X.left)
    (h : e.hom.hom.hom.left ≫ pullbackProjection f L = p ≫ q) :
    ((t ≫ (pullbackSectionVia f L e z).left) ≫ p) ≫ q = t ≫ (f ≫ z.left) := by
  have hx := pullbackSectionVia_project_left f L e z
  have hf : (toUnit (Over.mk f)).left = f := by simp
  rw [Category.assoc, ← h, Category.assoc, hx, Over.comp_left, hf]

private theorem eq_toUnit_comp_of_left {S : Scheme} {T X : Over S}
    (y : T ⟶ X) (z : 𝟙_ (Over S) ⟶ X)
    {f : T.left ⟶ S} (hf : T.hom = f) (hy : y.left = f ≫ z.left) :
    y = toUnit T ≫ z := by
  apply Over.OverMorphism.ext
  have ht : (toUnit T).left = T.hom := by simp
  exact hy.trans (congrArg (fun w => w ≫ z.left) (ht.trans hf)).symm

local notation "complexSection" => pullbackSectionVia b G D.complexDirectGroupSchemeIso
local notation "realProjection" => pullbackProjection (scalarBaseMap ℚ ℝ) G
local notation "complexProjection" =>
  pullbackProjection DeligneTorus.complexBaseMap (D.rationalBaseChange (scalarBaseMap ℚ ℝ))

omit [IsScalarTower E K A] in
private theorem complexAffineRationalPoint_projection
    (y : complexTest ⟶ D.complexRationalGroupScheme.X) :
    (D.complexAffineRationalPoint ℂ y).left = (y.left ≫ complexProjection) ≫ realProjection :=
  D.complexAffineRationalPoint_left ℂ y

omit [IsScalarTower E K A] in
private theorem complexProjection_comp :
    D.complexDirectGroupSchemeIso.hom.hom.hom.left ≫ pullbackProjection b G =
      complexProjection ≫ realProjection :=
  D.complexDirectGroupSchemeIso_hom_fst

omit [IsScalarTower E K A] in
private theorem complexAffinePoint_project_left
    (z : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ (G).X) :
    (D.complexAffineRationalPoint ℂ (complexAffineBaseIso.hom ≫ complexSection z)).left =
      b ≫ z.left := by
  let t := complexAffineBaseIso.hom
  let x := complexSection z
  have hp := complexAffineRationalPoint_projection D (t ≫ x)
  have hc := pullbackSectionVia_project_iterated b G D.complexDirectGroupSchemeIso z
    t.left complexProjection realProjection (complexProjection_comp D)
  have ht := congrArg
    (fun w : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) => w ≫ (b ≫ z.left))
    complexAffineBaseIso_hom_left
  exact hp.trans (hc.trans (ht.trans (Category.id_comp (b ≫ z.left))))

omit [IsScalarTower E K A] in
private theorem complexAffinePoint_project (z : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ (G).X) :
    D.complexAffineRationalPoint ℂ (complexAffineBaseIso.hom ≫ complexSection z) =
      toUnit (testSpec (CommAlgCat.of ℚ ℂ)) ≫ z :=
  eq_toUnit_comp_of_left _ z rationalTest_hom (complexAffinePoint_project_left D z)

omit [IsScalarTower E K A] in
private theorem rationalSection_apply (R : CommAlgCat ℚ) (gamma : (σ).similitudes) :
    D.rationalAffinePointsEquiv R (toUnit (testSpec R) ≫ rationalSchemePoint D gamma) =
      (σ).diagonalPoints R gamma := by
  let a : CommAlgCat.of ℚ ℚ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ R)
  let f := (algSpec (CommRingCat.of ℚ)).map a.op
  let i : testSpec (CommAlgCat.of ℚ ℚ) ⟶ 𝟙_ (Over (Spec (CommRingCat.of ℚ))) := (ringTestSelfIso ℚ).hom
  let x := rationalSchemePoint D gamma
  let q := rationalCoeffEquiv ℚ G x
  let eQ := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)
  let e := D.rationalAffinePointsEquiv R
  have hx : toUnit (testSpec R) ≫ x =
      (G).affinePointMap a q := by
    rw [affinePointMap_apply]
    change toUnit (testSpec R) ≫ x = f ≫ (i ≫ x)
    exact (congrArg (fun h => h ≫ x) (toUnit_unique (toUnit (testSpec R)) (f ≫ i))).trans
      (Category.assoc f i x)
  have hq : D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ) q = (σ).diagonalPoints ℚ gamma := by
    let y := (σ).diagonalPoints ℚ gamma
    exact (congrArg eQ ((rationalCoeffEquiv ℚ G).apply_symm_apply (eQ.symm y))).trans
      (eQ.apply_symm_apply y)
  exact (congrArg e hx).trans
    ((D.rationalAffinePointsEquiv_naturality a q).trans
      ((congrArg ((σ).baseChangeMap a) hq).trans ((σ).pointsMap_diagonalPoints a.hom gamma)))

private def coefficientEquiv :
    Γ((terminal).left, ⊤) ≃+* ℂ :=
  (Scheme.Γ.mapIso ((Over.forget _).mapIso complexAffineBaseIso).op).commRingCatIsoToRingEquiv.trans
    (Corepresented.affineSectionsAlgEquiv (R := CommRingCat.of ℂ) (CommAlgCat.of ℂ ℂ)).toRingEquiv

private def splitMatrixAt {m : ℕ} {I : Type} [Finite I]
    (z : terminal ⟶ (GeneralLinearProduct.groupScheme m I (CommRingCat.of ℂ)).X)
    (i : I) : Matrix (Fin m) (Fin m) Γ((terminal).left, ⊤) :=
  (GeneralLinearProduct.pointsEquiv m I (CommRingCat.of ℂ) terminal z).1 i

private def ComplexCoordinatesSeparable {m : ℕ} {I : Type} [Finite I]
    (z : terminal ⟶ (GeneralLinearProduct.groupScheme m I (CommRingCat.of ℂ)).X) : Prop :=
  ∀ i : I, ((splitMatrixAt z i).map coefficientEquiv).charpoly.Separable

private theorem affineCoordinates_charpoly_separable (gamma : (σ).similitudes)
    (hgamma : IsRegularRational D gamma) (τ : E →+* ℝ)
    (y : complexTest ⟶ D.complexRationalGroupScheme.X)
    (hy : D.complexAffineRationalPoint ℂ y =
      toUnit (testSpec (CommAlgCat.of ℚ ℂ)) ≫ rationalSchemePoint D gamma) :
    ((D.complexAffinePointMatrices C ℂ y τ).1).charpoly.Separable := by
  let a : A := (σ).underlyingUnit gamma
  let := D.finite
  let := D.central
  let := D.simple
  have h := D.complexAffinePointMatrices_rational C ℂ y
  refine (congrArg (fun M : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ ×
      Matrix (Fin n) (Fin n) ℂ => (M τ).1.charpoly.Separable) h).mpr ?_
  have hr := (congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℂ)) hy).trans
    (rationalSection_apply D (CommAlgCat.of ℚ ℂ) gamma)
  refine (congrArg (fun v : (σ).Points ℂ => ((C.scalarMatrixEquiv D.totallyRealBasis ℂ
    v.val.1 τ).1).charpoly.Separable) hr).mpr ?_
  change ((C.scalarMatrixEquiv D.totallyRealBasis ℂ ((1 : ℂ) ⊗ₜ[ℚ] a) τ).1).charpoly.Separable
  rw [C.scalarMatrixEquiv_tmul, one_smul]
  simp only [Algebra.algebraMap_self]
  let : Algebra E ℝ := τ.toAlgebra
  let : Algebra K ℂ := (Φ τ).toAlgebra
  have hp := FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) a
  change (reducedCharpoly K A a).map (Φ τ) = (C.evaluation a τ).charpoly at hp
  exact (congrArg Polynomial.Separable hp).mp (Polynomial.Separable.map (f := Φ τ) hgamma)

private theorem complexPointMatrices_fst_restrict (x : terminal ⟶ D.complexRationalGroupScheme.X)
    (τ : E →+* ℝ) :
    (D.complexPointMatrices C complexTest (complexAffineBaseIso.hom ≫ x) τ).1 =
      (D.complexPointMatrices C terminal x τ).1.map complexAffineBaseIso.hom.left.appTop.hom :=
  congrArg
    (fun z : ((E →+* ℝ) → Matrix.GeneralLinearGroup (Fin n) Γ((complexTest).left, ⊤)) ×
      Γ((complexTest).left, ⊤)ˣ => (z.1 τ : Matrix (Fin n) (Fin n) Γ((complexTest).left, ⊤)))
    (D.complexGroupPointsEquiv_naturality C complexAffineBaseIso.hom x)

private theorem map_coefficientEquiv {m : ℕ} (M : Matrix (Fin m) (Fin m) Γ((terminal).left, ⊤)) :
    (M.map complexAffineBaseIso.hom.left.appTop.hom).map
        (Corepresented.affineSectionsAlgEquiv (R := CommRingCat.of ℂ) (CommAlgCat.of ℂ ℂ)) =
      M.map coefficientEquiv := by
  ext i j
  rfl

private theorem complexAffinePointMatrices_fst_normalize
    (x : terminal ⟶ D.complexRationalGroupScheme.X) (τ : E →+* ℝ) :
    (D.complexAffinePointMatrices C ℂ (complexAffineBaseIso.hom ≫ x) τ).1 =
      (D.complexPointMatrices C terminal x τ).1.map coefficientEquiv := by
  let y := complexAffineBaseIso.hom ≫ x
  let sections := Corepresented.affineSectionsAlgEquiv (R := CommRingCat.of ℂ) (CommAlgCat.of ℂ ℂ)
  exact (congrArg Prod.fst (D.complexAffinePointMatrices_sections C ℂ y τ)).trans
    ((congrArg (fun M => Matrix.map M sections) (complexPointMatrices_fst_restrict D C x τ)).trans
      (map_coefficientEquiv (D.complexPointMatrices C terminal x τ).1))

private theorem splitMatrixAt_complexIso (x : terminal ⟶ D.complexRationalGroupScheme.X)
    (τ : E →+* ℝ) :
    splitMatrixAt (x ≫ (D.complexGroupSchemeIso C).hom.hom.hom) τ =
      (D.complexPointMatrices C terminal x τ).1 :=
  (congrArg (fun z : ((E →+* ℝ) → Matrix.GeneralLinearGroup (Fin n) Γ((terminal).left, ⊤)) ×
      Γ((terminal).left, ⊤)ˣ => (z.1 τ : Matrix (Fin n) (Fin n) Γ((terminal).left, ⊤)))
    (D.complexGroupSchemeIso_hom_points C terminal x)).trans
      (D.complexGroupPointsEquiv_matrix C terminal x τ)

private theorem complexCoordinatesSeparable_of_affine (x : terminal ⟶ D.complexRationalGroupScheme.X)
    (h : ∀ τ : E →+* ℝ,
      (D.complexAffinePointMatrices C ℂ (complexAffineBaseIso.hom ≫ x) τ).1.charpoly.Separable) :
    ComplexCoordinatesSeparable (x ≫ (D.complexGroupSchemeIso C).hom.hom.hom) := by
  intro τ
  have hm := congrArg (fun M => Matrix.map M coefficientEquiv) (splitMatrixAt_complexIso D C x τ)
  have hn := complexAffinePointMatrices_fst_normalize D C x τ
  exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.Separable) (hm.trans hn.symm)).mpr
    (h τ)

private theorem splitCoordinates_charpoly_separable (gamma : (σ).similitudes)
    (hgamma : IsRegularRational D gamma) :
    ComplexCoordinatesSeparable
      (complexSection (rationalSchemePoint D gamma) ≫ (D.complexGroupSchemeIso C).hom.hom.hom) :=
  complexCoordinatesSeparable_of_affine D C (complexSection (rationalSchemePoint D gamma))
    (fun τ => affineCoordinates_charpoly_separable D C gamma hgamma τ _
      (complexAffinePoint_project D (rationalSchemePoint D gamma)))

private theorem centralizerTorus_of_complexCoordinates
    {L H : GroupScheme (Spec (CommRingCat.of ℚ))} {j : H ⟶ L}
    {L' : GroupScheme (Spec (CommRingCat.of ℂ))} {m : ℕ} {I : Type} [Finite I]
    (z : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ L.X)
    (hj : (L.pointCentralizer z).IsRepresentedBy j)
    (e : L' ≅ (GroupScheme.baseChange b).obj L)
    (f : L' ≅ GeneralLinearProduct.groupScheme m I (CommRingCat.of ℂ))
    (hsep : ComplexCoordinatesSeparable (pullbackSectionVia b L e z ≫ f.hom.hom.hom)) :
    IsTorus H := by
  have hjb : (((GroupScheme.baseChange b).obj L).pointCentralizer
      (pullbackSection b L z)).IsRepresentedBy ((GroupScheme.baseChange b).map j) :=
    (pointCentralizer_baseChange L b z) ▸ hj.baseChange b
  have hc := isRepresentedBy_pointCentralizer_comp_iso hjb e.symm
  have hs := isRepresentedBy_pointCentralizer_comp_iso hc f
  exact IsTorus.of_baseChange (K := ℂ)
    (GeneralLinearProduct.regularMatrixProductCentralizer _ coefficientEquiv hsep hs).isTorus

/-- The rational scheme centralizer of a rational point with separable reduced
characteristic polynomial is a torus. -/
def RegularRationalCentralizerTorusStatement {E K A : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : Prop :=
  ∀ (gamma : D.rationalInvolution.similitudes), IsRegularRational D gamma →
    IsTorus (rationalCentralizer D gamma).group

/-- The complex representative is split by the matrix charts, so its rational
form is a torus. -/
theorem regularRationalCentralizerTorus : RegularRationalCentralizerTorusStatement D C := by
  intro gamma hgamma
  exact centralizerTorus_of_complexCoordinates (L := G) (rationalSchemePoint D gamma)
    (rationalCentralizer D gamma).represents D.complexDirectGroupSchemeIso
    (D.complexGroupSchemeIso C) (splitCoordinates_charpoly_separable D C gamma hgamma)

end Langlands.Shimura.PEL.KottwitzPointCount
