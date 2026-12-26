import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer
import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.GroupScheme.SemisimplePointCentralizerReductive
import Langlands.GroupScheme.SteinbergCentralizerConnected
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Absolute.SemisimplePointMaximalTorusProof
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Geometry.Building.Kottwitz.CocenterCocharacterExactness

/-! # Reductivity and connectedness of centralizers of semisimple points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup

namespace SemisimpleCentralizerProof

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- If the derived group of `G` is simply connected, the coroots of a root datum of the
geometric base change of a maximal torus of `G` span a saturated sublattice of its
cocharacter lattice. -/
theorem isTorsionFree_quotient_corootSpan (K : Type u) [Field K] [Algebra F K]
    [IsSepClosure F K] [Algebra.IsAlgebraic F K]
    (hG : IsConnectedReductive G) (hsc : HasSimplyConnectedDerivedGroup G) (a : Choice F G)
    {J : Type u}
    {P : RootDatum J (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      a.torus)) (a.lattice K)}
    (hP : haveI := (connectedReductiveFieldExtensionStatement F K G hG).isAffineHom
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P) :
    Module.IsTorsionFree ℤ (a.lattice K ⧸ P.corootSpan ℤ) := by
  let c : Geometry.Building.Kottwitz.Cocenter F G :=
    Classical.choice (Geometry.Building.Kottwitz.nonempty_cocenter F G hG)
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hTE : IsSplitTorus (GaloisPointComparison.baseChanged F K a.torus.toGrp) :=
    toriAreSplit_of_isSepClosed K _
      (IsTorus.baseChange_of_isAlgebraic F K a.torus.toGrp a.isMaximal.1)
  let e := Geometry.Building.Kottwitz.cocenterCocharacterEquiv a hsc c K hTE
  have : Module.IsTorsionFree ℤ (Geometry.Building.Kottwitz.geometricCocharacters F K c.torus) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K
      (IsTorus.baseChange_of_isAlgebraic F K c.torus.toGrp c.isTorus)
  have : Module.IsTorsionFree ℤ (a.atChoice K) :=
    e.injective.moduleIsTorsionFree _ (fun n x => map_zsmul _ n x)
  let e' := Submodule.quotEquivOfEq _ _ (a.corootImage_eq_corootSpan hG hP)
  exact e'.symm.injective.moduleIsTorsionFree _ (fun n x => map_zsmul _ n x)

/-- **Steinberg's connectedness theorem in characteristic zero.** If the derived group of a
connected reductive group `G` is simply connected, every closed subgroup representing the
centralizer of a semisimple rational point of `G` has connected underlying space. -/
theorem connectedSpace_of_simplyConnected [CharZero F] (hG : IsConnectedReductive G)
    (hsc : HasSimplyConnectedDerivedGroup G) (x : rationalPoints G)
    (hx : SemisimplePoint.IsSemisimple x) {C : GroupScheme (Spec (CommRingCat.of F))}
    {j : C ⟶ G} (hrep : (G.pointCentralizer x).IsRepresentedBy j)
    (hclosed : IsClosedSubgroup j) [Smooth C.X.hom] [IsAffineHom C.X.hom] :
    ConnectedSpace C.X.left := by
  let K := AlgebraicClosure F
  let b := Spec.map (CommRingCat.ofHom (algebraMap F K))
  obtain ⟨hbs, hbf, hbq⟩ := fieldExtension_fpqc F K
  let : Surjective b := hbs
  let : Flat b := hbf
  let : QuasiCompact b := hbq
  let GK := (GroupScheme.baseChange b).obj G
  have hGK : IsConnectedReductive GK := connectedReductiveFieldExtensionStatement F K G hG
  let := hGK.smooth
  let := hGK.isAffineHom
  let := hGK.connectedSpace
  let := isAffine_of_isAffineHom GK.X.hom
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  -- The base change of `x` is semisimple.
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  let ρK := ρ.baseChange b
  have hρK : IsClosedSubgroup ρK := ρ.isClosedSubgroup_baseChange b hρ
  let xK := geometricRationalPointHom (K := K) G x
  have hmat : (ρK.rationalMatrix xK : Matrix (Fin n) (Fin n) K) =
      (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F).map (algebraMap F K) := by
    change ((ρ.baseChange b).rationalMatrix (geometricRationalPointHom (K := K) G x) :
      Matrix (Fin n) (Fin n) K) = _
    rw [geometricRationalPointHom_apply, ρ.rationalMatrix_baseChange_geometricRationalPoint]
    rfl
  have hy : SemisimplePoint.IsSemisimple xK := by
    apply Stabilization.Geometric.semisimple_of_closed_matrix ρK hρK xK
    rw [hmat]
    exact SemisimplePointCentralizer.isSemisimple_toLin'_map K _ (hx n ρ)
  obtain ⟨T', j', t', hj', ht'⟩ := semisimplePointMaximalTorus K GK xK hy
  -- The base change of `C` represents the centralizer of the base change of `x`.
  have hrepK : (GK.pointCentralizer xK).IsRepresentedBy ((GroupScheme.baseChange b).map j) := by
    have h1 := hrep.baseChange b
    rw [pointCentralizer_baseChange] at h1
    have hxK : xK = (baseChangeBasePointsEquiv b G).symm (toUnit (Over.mk b) ≫ x) :=
      SemisimplePointCentralizer.geometricRationalPointHom_eq_symm_toUnit (K := K) G x
    rw [hxK]
    exact h1
  have hclosedK : IsClosedSubgroup ((GroupScheme.baseChange b).map j) := hclosed.baseChange b
  -- A split maximal torus of `G_K` with a saturated coroot lattice.
  let a : Choice F G := Classical.choice (nonempty_choice F G hG)
  have hsplit := toriAreSplit_of_isSepClosed K
  have hiK := Choice.isMaximalSplitTorus_baseChange (E := K) hG a
  have hi := hiK.isMaximalTorus hsplit
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence K GK hGK _ hiK.1.1 _ hi
  have := isTorsionFree_quotient_corootSpan K hG hsc a hP
  -- Conjugate the torus through `x_K` onto the split torus.
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K GK T' _ j' _ hj' hi
  let e := GK.innerIso g
  have hrep' := isRepresentedBy_pointCentralizer_comp_iso hrepK e
  have hpt : xK ≫ e.hom.hom.hom = (t' ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom := by
    rw [← ht']
    have h := congrArg (fun f => t' ≫ f.hom.hom) hg
    simp only [Grp.comp_hom_hom] at h
    simp only [Category.assoc]
    exact h
  rw [hpt] at hrep'
  have h := SteinbergCentralizer.connectedSpace_of_isRepresentedBy hGK hiK.1.1 hi hP _ hrep'
    (hclosedK.comp_iso e)
  exact connectedSpace_of_baseChange b C h

end SemisimpleCentralizerProof

open SemisimpleCentralizerProof in
/-- The connected centralizer of a semisimple point is reductive, and the full centralizer is
connected reductive when the derived group is simply connected. -/
theorem semisimpleCentralizer : SemisimpleCentralizerStatement.{u} := by
  intro F _ _ G hG x hx
  let R := fullCentralizer hG x
  obtain ⟨_, h1⟩ :=
    GroupScheme.semisimplePointCentralizerReductive G hG x hx R.group R.hom R.represents R.closed
  refine ⟨h1, fun hsc => ?_⟩
  have : ConnectedSpace R.group.X.left :=
    connectedSpace_of_simplyConnected hG hsc x hx R.represents R.closed
  let idR : R.group ⟶ R.group := 𝟙 _
  have : IsOpenImmersion idR.hom.hom.left := by
    simp only [idR, Grp.id_hom_hom, Over.id_left]
    infer_instance
  have : IsClosedImmersion idR.hom.hom.left := by
    simp only [idR, Grp.id_hom_hom, Over.id_left]
    infer_instance
  exact IsConnectedReductive.of_iso (isoOfIsOpenImmersion R.group idR) h1

end Langlands.Stabilization.Geometric.Descent
