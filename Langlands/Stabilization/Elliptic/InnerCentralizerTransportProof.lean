import Langlands.Stabilization.Elliptic.InnerCentralizerTransport
import Langlands.Stabilization.Elliptic.InnerTorusTransport
import Langlands.Stabilization.Elliptic.RegularTransferReduction
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.Stabilization.Singular.GeometricTwistProof
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace InnerCentralizer

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "bK" => algebraBaseMap F (AlgebraicClosure F)
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

private theorem comparePoints (e : InnerIdentification J G)
    (x : rationalPoints ((BC).obj J)) :
    baseChangeBasePointsEquiv bK G (x ≫ e.ψ.toBaseChangeIso.hom.hom.hom) =
      e.ψ.toFun (𝟙 _) (baseChangeBasePointsEquiv bK J x) := by
  have hx := TwistedElliptic.InnerFormCochain.geomIso_toBaseChangeIso e.ψ
    (TwistedElliptic.geomEquiv J x)
  change baseChangeBasePointsEquiv bK G ((baseChangeBasePointsEquiv bK J).symm
      (baseChangeBasePointsEquiv bK J x) ≫ e.ψ.toBaseChangeIso.hom.hom.hom) = _ at hx
  rw [MulEquiv.symm_apply_apply] at hx
  exact hx

private theorem conjugate (e : InnerIdentification J G) (y : StrongRepresentative F J)
    (x : SectionPoints F G) (g : Lie.AffinePoints G K)
    (hg : g * e.ψ.toFun (𝟙 _) (extendSection F J K y.element) * g⁻¹ =
      extendSection F G K x) :
    let c := (baseChangeBasePointsEquiv bK G).symm g
    (((BC).obj G).pointCentralizer (baseChangeSectionHom bK G x)).IsRepresentedBy
      (((BC).map y.a.inclusion ≫ e.ψ.toBaseChangeIso.hom) ≫
        (((BC).obj G).innerIso c).hom) := by
  intro c
  apply RationalCentralizer.isRepresentedBy_conj
    (isRepresentedBy_pointCentralizer_comp_iso (StrongDescent.isRepresentedBy_baseChange y)
      e.ψ.toBaseChangeIso)
  apply (baseChangeBasePointsEquiv bK G).injective
  rw [map_mul, map_mul, map_inv, comparePoints, baseChangeBasePointsEquiv_baseChangeSectionHom,
    baseChangeBasePointsEquiv_baseChangeSectionHom, MulEquiv.apply_symm_apply]
  exact hg

set_option maxHeartbeats 600000 in
private theorem choice (e : InnerIdentification J G) (hJ : IsConnectedReductive J)
    (hG : IsConnectedReductive G)
    (a : Choice F G) (y : StrongRepresentative F J) (x : SectionPoints F G)
    (g : Lie.AffinePoints G K)
    (hg : g * e.ψ.toFun (𝟙 _) (extendSection F J K y.element) * g⁻¹ =
      extendSection F G K x) :
    ∃ (b : Choice F G) (t : rationalPoints b.torus.toGrp),
      rationalPoints.map b.inclusion t = x ∧
      (G.pointCentralizer x).IsRepresentedBy b.inclusion := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have : Smooth J.X.hom := hJ.smooth
  obtain ⟨T, j, hj, hclosed⟩ := G.pointCentralizer_isClosedRepresentable x
  have hbase := RationalCentralizer.isRepresentedBy_baseChange hj
  have hconj := conjugate e y x g hg
  let i := hconj.isoOfIsRepresentedBy hbase
  have hT : IsTorus T := IsTorus.of_baseChange («K» := K)
    (IsTorus.of_iso i.symm (IsTorus.baseChange y.a.isMaximal.1))
  let B := RationalCentralizer.commOfTorus T hT
  have hmax : IsMaximalTorus (T := (TC).obj y.a.torus) ((BC).map y.a.inclusion) :=
    (maximalTorusBaseChange F K J y.a.torus y.a.inclusion y.a.isMaximal.1
      y.a.isMaximal.2.1).mp y.a.isMaximal
  let c := (baseChangeBasePointsEquiv bK G).symm g
  have hi : i.hom ≫ (BC).map j = ((BC).map y.a.inclusion ≫ e.ψ.toBaseChangeIso.hom) ≫
      (((BC).obj G).innerIso c).hom :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  have hmax' : IsMaximalTorus (T := (TC).obj B) ((BC).map j) := by
    have hc := (hmax.comp_iso e.ψ.toBaseChangeIso).comp_iso (((BC).obj G).innerIso c)
    rw [← hi] at hc
    have h := IsMaximalTorus.iso_comp (T := (TC).obj y.a.torus)
      (T' := (TC).obj B) i.symm hc
    rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at h
    exact h
  let b : Choice F G :=
    { a with
      torus := B
      inclusion := j
      isMaximal := IsMaximalTorus.of_baseChange hclosed hmax' }
  obtain ⟨t, ht⟩ := RationalCentralizer.exists_point_of_isRepresentedBy hj
  exact ⟨b, t, ht, hj⟩

private theorem scMap (a : Choice F J) (b : Choice F G)
    (φ : (BC).obj J ≅ (BC).obj G) (f : a.torus ≅ b.torus)
    (hf : MatchesTori K a b φ ((TC).mapIso f)) :
    ∃ p : a.scLattice K →ₗ[ℤ] b.scLattice K, ∀ ν,
      b.corootMap K (p ν) = a.corootMap K ν ≫ (TC).map f.hom := by
  have h : ∀ ν : a.scLattice K, ∃ w : b.scLattice K,
      b.corootMap K w = a.corootMap K ν ≫ (TC).map f.hom :=
    fun ν => hf.mem_corootImage (ν := a.corootMap K ν) ⟨ν, rfl⟩
  choose p hp using h
  have hadd : ∀ m n, p (m + n) = p m + p n := by
    intro m n
    apply b.corootMap_injective K
    rw [hp, map_add, map_add, hp, hp, Preadditive.add_comp]
  exact ⟨(AddMonoidHom.mk' p hadd).toIntLinearMap, hp⟩

set_option maxHeartbeats 600000 in
private theorem elliptic [NumberField F] (a : Choice F J) (b : Choice F G)
    (φ : (BC).obj J ≅ (BC).obj G) (f : a.torus ≅ b.torus)
    (hf : MatchesTori K a b φ ((TC).mapIso f)) (ha : IsEllipticTorus a) :
    IsEllipticTorus b := by
  obtain ⟨p, hp⟩ := scMap a b φ f hf
  obtain ⟨q, hq⟩ := scMap b a φ.symm f.symm hf.symm
  have hpq (w : b.scLattice K) : p (q w) = w := by
    apply b.corootMap_injective K
    rw [hp, hq, Iso.symm_hom, Category.assoc, ← Functor.map_comp, f.inv_hom_id,
      (TC).map_id, Category.comp_id]
  have he (σ : Gal(K/F)) (ν : a.scLattice K) : p (scAction a σ ν) = scAction b σ (p ν) := by
    apply b.corootMap_injective K
    rw [hp, ← a.corootMap_galois K σ ν, ← b.corootMap_galois K σ (p ν), hp,
      cocharacter_galois_comp]
  intro l hl
  have hz : l.comp p = 0 := ha _ fun σ ν => by
    rw [LinearMap.comp_apply, he, hl, LinearMap.comp_apply]
  apply LinearMap.ext
  intro w
  have hv := DFunLike.congr_fun hz (q w)
  rw [LinearMap.comp_apply, hpq] at hv
  exact hv

private theorem constant {S : Scheme} (H : GroupScheme S) (g : Over.mk (𝟙 S) ⟶ H.X) :
    H.constantPoint g (Over.mk (𝟙 S)) = g := by
  unfold constantPoint
  refine Eq.trans (congrArg (fun f : Over.mk (𝟙 S) ⟶ Over.mk (𝟙 S) => f ≫ g) ?_)
    (Category.id_comp g)
  apply Over.OverMorphism.ext
  rfl

set_option maxHeartbeats 600000 in
private theorem matchesTori (e : InnerIdentification J G) (hG : IsConnectedReductive G)
    (a : Choice F J) (b : Choice F G) (i : a.torus ≅ b.torus) (g : Lie.AffinePoints G K)
    (hi : ∀ t : Lie.AffinePoints a.torus.toGrp K,
      (t ≫ (CommGroupScheme.groupHom i.hom).hom.hom) ≫ b.inclusion.hom.hom =
        g * e.ψ.toFun (𝟙 _) (t ≫ a.inclusion.hom.hom) * g⁻¹) :
    MatchesTori K a b e.ψ.toBaseChangeIso ((TC).mapIso i) := by
  have : Smooth a.torus.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting a.isMaximal.1).smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth ((BC).obj a.torus.toGrp).X.hom := by
    change Smooth (Limits.pullback.snd a.torus.toGrp.X.hom bK)
    infer_instance
  have : IsReduced ((BC).obj a.torus.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ ((BC).obj a.torus.toGrp).X.hom
  have : IsSeparated ((BC).obj G).X.hom := by
    change IsSeparated (Limits.pullback.snd G.X.hom bK)
    infer_instance
  refine ⟨(baseChangeBasePointsEquiv bK G).symm g, ?_⟩
  apply Grp.hom_ext
  change _ = (((BC).map (CommGroupScheme.groupHom i.hom)) ≫ (BC).map b.inclusion).hom.hom
  apply GeometricTwist.hom_ext_cover
  intro t
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [comp_innerIso_hom, constant]
  apply (baseChangeBasePointsEquiv bK G).injective
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, comparePoints,
    baseChangeBasePointsEquiv_comp, baseChangeBasePointsEquiv_comp, baseChangeBasePointsEquiv_comp]
  exact (hi _).symm

end InnerCentralizer

open InnerCentralizer in
/-- Transport a strongly regular elliptic representative to a prescribed
rational point in the geometric conjugacy class of its inner twist. -/
theorem innerCentralizerTransport : InnerCentralizerTransportStatement := by
  intro F _ _ J G e hJ hG ha y x hx
  obtain ⟨a⟩ := ha
  obtain ⟨g, hg⟩ := isConj_iff.mp hx.symm
  obtain ⟨b, t, ht, hb⟩ := choice e hJ hG a y x g hg
  have : IsAffineHom y.a.torus.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting y.a.isMaximal.1).isAffineHom
  have : IsAffineHom b.torus.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting b.isMaximal.1).isAffineHom
  obtain ⟨i, hit, hi⟩ := InnerTorusTransport.exists_torusIso (F := F) e.ψ
    (GeometricTwist.isInnerGeometric hJ hG e) y.centralizer hb y.t t rfl ht g hg
  let f : y.a.torus ≅ b.torus := RationalCentralizer.commIso i
  have hmatch := matchesTori e hG y.a b f g hi
  have hell := elliptic y.a b e.ψ.toBaseChangeIso f hmatch y.elliptic
  have hrep : (G.pointCentralizer (rationalPoints.map b.inclusion t)).IsRepresentedBy
      b.inclusion := ht.symm ▸ hb
  let r : StrongRepresentative F G := ⟨b, t, hell, hrep⟩
  refine ⟨r, ht, f, g, hit, fun z => ?_⟩
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc]
  exact hi z

end Langlands.Stabilization.Elliptic
