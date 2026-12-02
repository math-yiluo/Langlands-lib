import Langlands.AbelianScheme.NeronModelPoints
import Langlands.AbelianScheme.Tate.PointHomPrimeAdic
import Langlands.AbelianScheme.ToricWeilBundleExtension
import Langlands.AbelianScheme.ToricWeilGenericComparison
import Langlands.GroupScheme.IntegralModel
import Mathlib.Algebra.Ring.GeomSum

/-! # Specializing the finite Weil pairing on a smooth trait model -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.GroupScheme.ToricPairing

namespace Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback
local notation "ε" => ToricPairing.unitPoint
local notation "mulBy" G "," n:arg => (GroupScheme.multiplication G (n : ℤ)).hom.hom
local notation "TateLevel" => GroupScheme.Tate.Level
local notation "onLevel" => GroupScheme.Tate.pointLevelMap

private lemma spec_apply_unit_map {R R' : Type u} [CommRing R] [CommRing R']
    (f : R →+* R') (a : Γ(Spec (CommRingCat.of R), ⊤)ˣ) :
    (Scheme.ΓSpecIso (CommRingCat.of R')).hom
        (Units.map (Spec.map (CommRingCat.ofHom f)).appTop.hom.toMonoidHom a).val =
      f ((Scheme.ΓSpecIso (CommRingCat.of R)).hom a.val) :=
  congrArg (fun h : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of R' => h a.val)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

private lemma generic_units_injective (W K : Type u) [CommRing W] [IsDomain W]
    [Field K] [Algebra W K] [IsFractionRing W K] :
    Function.Injective (Units.map (Spec.algebraMap W K).appTop.hom.toMonoidHom) := by
  intro a b h
  apply Units.ext
  apply (Scheme.ΓSpecIso (CommRingCat.of W)).commRingCatIsoToRingEquiv.injective
  apply IsFractionRing.injective W K
  change algebraMap W K ((Scheme.ΓSpecIso (CommRingCat.of W)).hom a.val) =
    algebraMap W K ((Scheme.ΓSpecIso (CommRingCat.of W)).hom b.val)
  rw [← spec_apply_unit_map (algebraMap W K) a, ← spec_apply_unit_map (algebraMap W K) b, h]

private lemma unit_eq_one_of_pow_and_special {W : Type u} [CommRing W] [IsDomain W]
    [IsLocalRing W] {n : ℕ} (hn : IsUnit (n : W)) (a : Γ(Spec (CommRingCat.of W), ⊤)ˣ)
    (ha : a ^ n = 1)
    (hs : Units.map (geometricSpecialPoint W).appTop.hom.toMonoidHom a = 1) : a = 1 := by
  let k := AlgebraicClosure (ResidueField W)
  let f := (algebraMap (ResidueField W) k).comp (residue W)
  have hf : Spec.map (CommRingCat.ofHom f) = geometricSpecialPoint W :=
    Spec.map_comp (CommRingCat.ofHom (residue W)) (CommRingCat.ofHom (algebraMap (ResidueField W) k))
  let e := (Scheme.ΓSpecIso (CommRingCat.of W)).commRingCatIsoToRingEquiv
  let w := e a.val
  have hw : w ^ n = 1 := by
    rw [← map_pow]
    exact congrArg (fun b : Γ(Spec (CommRingCat.of W), ⊤)ˣ => e b.val) ha |>.trans (map_one e)
  have hw₀ : residue W w = 1 := by
    apply (algebraMap (ResidueField W) k).injective
    change f ((Scheme.ΓSpecIso (CommRingCat.of W)).hom a.val) = algebraMap (ResidueField W) k 1
    rw [← spec_apply_unit_map f a, hf, hs, Units.val_one, map_one, map_one]
  have hs₀ : residue W (∑ i ∈ Finset.range n, w ^ i) = residue W (n : W) := by
    simp [map_sum, hw₀]
  have hsum : (∑ i ∈ Finset.range n, w ^ i) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs₀
    exact (residue_ne_zero_iff_isUnit (n : W)).mpr hn hs₀.symm
  have hz : (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = 0 := by
    rw [geom_sum_mul, hw, sub_self]
  apply Units.ext
  apply e.injective
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hsum)).trans (map_one e).symm

private lemma baseChange_mul_left {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S)
    [IsCommMonObj G.X] (n : ℕ) :
    (mulBy ((GroupScheme.baseChange b).obj G), n).left ≫ pullback.fst G.X.hom b =
      pullback.fst G.X.hom b ≫ (mulBy G, n).left := by
  have hn := congrArg (fun f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj G =>
    f.hom.hom.left) (GroupScheme.multiplication_baseChange b G (n : ℤ))
  rw [← hn]
  change ((Over.pullback b).map (mulBy G, n)).left ≫ pullback.fst G.X.hom b = _
  exact pullback.lift_fst _ _ _

private lemma baseChange_unit_left {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S) :
    (ε ((GroupScheme.baseChange b).obj G)).left ≫ pullback.fst G.X.hom b =
      b ≫ (ε G).left := by
  simpa only [map_one] using baseChangeSectionHom_fst b G (ε G)

private lemma restrictPairingScalar {S S' : Scheme.{u}} {G : GroupScheme S}
    {G' : GroupScheme S'} {m : G.X ⟶ G.X} {m' : G'.X ⟶ G'.X} {b : S' ⟶ S}
    (hm : ε G ≫ m = ε G) (hm' : ε G' ≫ m' = ε G')
    (j : G'.X.left ⟶ G.X.left) (hj : j ≫ G.X.hom = G'.X.hom ≫ b)
    (he : (ε G').left ≫ j = b ≫ (ε G).left)
    (hn : m'.left ≫ j = j ≫ m.left)
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (y x : Over.mk (𝟙 S) ⟶ G.X) (y' x' : Over.mk (𝟙 S') ⟶ G'.X)
    (hy : y ≫ m = 1) (hx : x ≫ m = 1) (hy' : y' ≫ m' = 1) (hx' : x' ≫ m' = 1)
    (hyj : y'.left ≫ j = b ≫ y.left) (hxj : x'.left ≫ j = b ≫ x.left) :
    Units.map b.appTop.hom.toMonoidHom (structureAutScalar (pairingAut hm F C y x hy hx)) =
      structureAutScalar (pairingAut hm'
        (restrictAxisFrame j (squareMap j hj) (unitFirst_squareMap j hj he) F)
        (pullbackComparison (squareMap j hj) (squareMap j hj)
          (mapSecond_squareMap j hj hn) (mapFirst_squareMap j hj hn) C) y' x' hy' hx') := by
  rw [pairingAut_square hm hm' j hj he hn F C (sectionAlong b y) (sectionAlong b x)
      y' x' (sectionAlong_torsion hy) (sectionAlong_torsion hx) hy' hx' hyj hxj,
    pairingAut_sectionAlong hm F C y x hy hx b, structureAutScalar_pullback]
  rfl

private lemma pairingAut_eq_at_unit_of_torus {k : Type u} [Field k] [IsAlgClosed k]
    (J : GroupScheme (Spec (CommRingCat.of k))) [Smooth J.X.hom] [IsSeparated J.X.hom]
    [QuasiCompact J.X.hom] [IsIntegral J.X.left] [IsCommMonObj J.X] (I : Type u) [Finite I]
    {T : GroupScheme (Spec (CommRingCat.of k))} [IsCommMonObj T.X]
    (E : (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≅ T)
    (t : T ⟶ J) (n : ℕ) (B : LineBundle (square J.X))
    (F : (pb (unitFirst J)).obj B.obj ≅ structureModule J.X.left)
    (F₀ : (pb (unitSecond J)).obj B.obj ≅ structureModule J.X.left)
    (C : (pb (mapSecond (mulBy J, n))).obj B.obj ≅ (pb (mapFirst (mulBy J, n))).obj B.obj)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X)
    (x y v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ J.X)
    (hxz : z ≫ t.hom.hom = x) (hv : v = ε J)
    (hz : z ≫ (mulBy T, n) = 1) (hx : x ≫ (mulBy J, n) = 1)
    (hy : y ≫ (mulBy J, n) = 1) (hv₀ : v ≫ (mulBy J, n) = 1) :
    pairingAut (MonObj.one_comp (mulBy J, n)) F C y x hy hx =
      pairingAut (MonObj.one_comp (mulBy J, n)) F C v x hv₀ hx := by
  subst x v
  let D := (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp
  have hT : (mulBy T, n) ≫ t.hom.hom = t.hom.hom ≫ (mulBy J, n) :=
    congrArg (fun g : T ⟶ J => g.hom.hom) (GroupScheme.multiplication_naturality t (n : ℤ))
  have hD : (mulBy D, n) ≫ E.hom.hom.hom = E.hom.hom.hom ≫ (mulBy T, n) :=
    congrArg (fun g : D ⟶ T => g.hom.hom) (GroupScheme.multiplication_naturality E.hom (n : ℤ))
  have h := compareFibres_eq_of_torus J I E t (mulBy J, n) (mulBy T, n) (mulBy D, n) hT hD
    (MonObj.one_comp _) (MonObj.one_comp _) z y hz hy B F₀ C
  dsimp only at h
  unfold pairingAut
  rw [h]

variable {W K : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field K] [Algebra W K] [IsFractionRing W K]
  {G : GroupScheme (Spec (CommRingCat.of W))}
  {A : AbelianScheme (Spec (CommRingCat.of K))}

local notation "S" => Spec (CommRingCat.of W)
local notation "Sₖ" => Spec (CommRingCat.of K)
local notation "b" => Spec.algebraMap W K
local notation "k" => AlgebraicClosure (ResidueField W)
local notation "S₀" => Spec (CommRingCat.of k)
local notation "b₀" => geometricSpecialPoint W
local notation "Gₖ" => (GroupScheme.baseChange b).obj G
local notation "G₀" => (GroupScheme.baseChange b₀).obj G
local notation "sections" => Over.mk (𝟙 S)
local notation "pointsₖ" => Over.mk (𝟙 Sₖ)
local notation "points₀" => Over.mk (𝟙 S₀)
local notation "onGeneric" e:arg =>
  (postcompPoints pointsₖ (Iso.inv e)).comp (baseChangeSectionHom b G)
local notation "onSpecial" => baseChangeSectionHom b₀ G

private def sectionPairingScalar {U : Scheme.{u}} {H : GroupScheme U} [IsCommMonObj H.X]
    {n : ℕ} {B : (square H.X).Modules} (F : (pb (unitFirst H)).obj B ≅ structureModule H.X.left)
    (C : (pb (mapSecond (mulBy H, n))).obj B ≅ (pb (mapFirst (mulBy H, n))).obj B)
    (x y : TateLevel H (Over.mk (𝟙 U)) n) : Γ(U, ⊤)ˣ :=
  structureAutScalar (pairingAut (MonObj.one_comp (mulBy H, n)) F C y.toMul.val x.toMul.val
    (levelPoint_comp_multiplication y) (levelPoint_comp_multiplication x))

private lemma restrictPairingScalar_eq_at_unit [IsCommMonObj G.X]
    {J : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    [Smooth J.X.hom] [QuasiCompact J.X.hom] [IsSeparated J.X.hom] [IsIntegral J.X.left]
    [IsCommMonObj J.X] {T : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    [IsCommMonObj T.X] (I : Type u) [Finite I]
    (E : (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≅ T)
    (t : T ⟶ J) (n : ℕ) (x y : TateLevel G sections n) (z : TateLevel T points₀ n)
    (f : (sections ⟶ G.X) →* (points₀ ⟶ J.X))
    (hxz : z.toMul.val ≫ t.hom.hom = f x.toMul.val)
    (j : J.X.left ⟶ G.X.left) (hj : j ≫ G.X.hom = J.X.hom ≫ b₀)
    (he : (ε J).left ≫ j = b₀ ≫ (ε G).left)
    (hn : (mulBy J, n).left ≫ j = j ≫ (mulBy G, n).left)
    (hleft : ∀ v : sections ⟶ G.X, (f v).left ≫ j = b₀ ≫ v.left)
    (B : LineBundle (square G.X))
    (F : (pb (unitFirst G)).obj B.obj ≅ structureModule G.X.left)
    (F₀ : (pb (unitSecond G)).obj B.obj ≅ structureModule G.X.left)
    (C : (pb (mapSecond (mulBy G, n))).obj B.obj ≅ (pb (mapFirst (mulBy G, n))).obj B.obj) :
    let ρ₀ := Units.map (b₀).appTop.hom.toMonoidHom
    ρ₀ (sectionPairingScalar F C x y) = ρ₀ (sectionPairingScalar F C x 0) := by
  let hm : ε G ≫ (mulBy G, n) = ε G := MonObj.one_comp _
  let hm₀ : ε J ≫ (mulBy J, n) = ε J := MonObj.one_comp _
  let ρ₀ := Units.map (b₀).appTop.hom.toMonoidHom
  let q := squareMap j hj
  let B₀ := (LineBundle.pullback q).obj B
  let F' := restrictAxisFrame j q (unitFirst_squareMap j hj he) F
  let F₀' := restrictAxisFrame j q (unitSecond_squareMap j hj he) F₀
  let C' := pullbackComparison q q (mapSecond_squareMap j hj hn) (mapFirst_squareMap j hj hn) C
  let sp := onLevel f n
  have hspecial (v : TateLevel G sections n) :
      ρ₀ (sectionPairingScalar F C x v) = sectionPairingScalar F' C' (sp x) (sp v) :=
    restrictPairingScalar hm hm₀ j hj he hn F C v.toMul.val x.toMul.val
      (sp v).toMul.val (sp x).toMul.val (levelPoint_comp_multiplication v)
      (levelPoint_comp_multiplication x)
      (levelPoint_comp_multiplication (sp v)) (levelPoint_comp_multiplication (sp x))
      (hleft v.toMul.val) (hleft x.toMul.val)
  have heunit : (sp 0).toMul.val = ε J := congrArg (fun a : TateLevel J points₀ n => a.toMul.val)
    (map_zero sp)
  change ρ₀ (sectionPairingScalar F C x y) = ρ₀ (sectionPairingScalar F C x 0)
  rw [hspecial y, hspecial 0]
  exact congrArg structureAutScalar (pairingAut_eq_at_unit_of_torus J I E t n B₀ F' F₀' C'
    z.toMul.val (sp x).toMul.val (sp y).toMul.val (sp 0).toMul.val hxz heunit
    (levelPoint_comp_multiplication z) (levelPoint_comp_multiplication (sp x))
    (levelPoint_comp_multiplication (sp y)) (levelPoint_comp_multiplication (sp 0)))

private lemma specialPairingScalar_eq_at_unit [Smooth G.X.hom] [QuasiCompact G.X.hom]
    [IsSeparated G.X.hom] [GeometricallyConnected G.X.hom] [IsCommMonObj G.X]
    {T : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    [IsCommMonObj T.X] (I : Type u) [Finite I]
    (E : (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≅ T)
    (t : T ⟶ G₀) (n : ℕ) (x y : TateLevel G sections n) (z : TateLevel T points₀ n)
    (hxz : z.toMul.val ≫ t.hom.hom = onSpecial x.toMul.val)
    (B : LineBundle (square G.X))
    (F : (pb (unitFirst G)).obj B.obj ≅ structureModule G.X.left)
    (F₀ : (pb (unitSecond G)).obj B.obj ≅ structureModule G.X.left)
    (C : (pb (mapSecond (mulBy G, n))).obj B.obj ≅ (pb (mapFirst (mulBy G, n))).obj B.obj) :
    let ρ₀ := Units.map (b₀).appTop.hom.toMonoidHom
    ρ₀ (sectionPairingScalar F C x y) = ρ₀ (sectionPairingScalar F C x 0) := by
  have : Smooth (G₀).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom b₀))
  have : IsSeparated (G₀).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom b₀))
  have : QuasiCompact (G₀).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom b₀))
  have : GeometricallyConnected (G₀).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom b₀))
  have : IsIntegral (G₀).X.left :=
    Langlands.AlgebraicGeometry.isIntegral_of_smooth_geometricallyConnected (G₀).X.hom
  exact restrictPairingScalar_eq_at_unit (J := G₀) I E t n x y z onSpecial hxz
    (pullback.fst G.X.hom b₀) pullback.condition
    (baseChange_unit_left b₀ G) (baseChange_mul_left b₀ G n)
    (baseChangeSectionHom_fst b₀ G) B F F₀ C

variable (P : PolarizedFiniteLevel.Prerequisites.{u}) (D : PolarizedFiniteLevel.DualWitness A)
  (lam : A ⟶ D.dual P)

local notation "β" => finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability D.hasDual D.inverseBundle D.evaluation
local notation "along" => GroupScheme.Tate.levelMap pointsₖ (groupHom lam)

include P D lam in
/-- On a smooth separated trait model with geometrically connected fibres, the generic
finite Weil pairing vanishes when the first section reduces to prime-to-residue-characteristic
torsion from a split torus. -/
theorem finiteWeilLevel_eq_zero_of_toric_specialization [Smooth G.X.hom] [QuasiCompact G.X.hom]
    [IsSeparated G.X.hom] [GeometricallyConnected G.X.hom] [IsCommMonObj G.X]
    (e : A.toGrp ≅ (GroupScheme.baseChange (Spec.algebraMap W K)).obj G)
    {T : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    [IsCommMonObj T.X] (I : Type u) [Finite I]
    (E : (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≅ T)
    (t : T ⟶ G₀) (n : ℕ) (hn : IsUnit (n : W))
    (x y : TateLevel G sections n) (z : TateLevel T points₀ n)
    (hxz : z.toMul.val ≫ t.hom.hom = onSpecial x.toMul.val) :
    β n pointsₖ (onLevel (onGeneric e) n x) (along n (onLevel (onGeneric e) n y)) = 0 := by
  let j := e.hom.hom.hom.left ≫ pullback.fst G.X.hom b
  have hj : IsPullback j A.X.hom G.X.hom b := by
    have : IsIso e.hom.hom.hom.left :=
      ((Grp.forget (Over Sₖ) ⋙ Over.forget Sₖ).mapIso e).isIso_hom
    have h : IsPullback e.hom.hom.hom.left A.X.hom (pullback.snd G.X.hom b) (𝟙 Sₖ) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id]
      exact e.hom.hom.hom.w
    simpa only [j, Category.id_comp] using h.paste_horiz (IsPullback.of_hasPullback G.X.hom b)
  have heu : (ε A.toGrp).left ≫ j = b ≫ (ε G).left := by
    have h : ε A.toGrp ≫ e.hom.hom.hom = ε Gₖ := MonObj.one_comp _
    change (ε A.toGrp).left ≫ (e.hom.hom.hom.left ≫ pullback.fst G.X.hom b) = _
    rw [← Category.assoc, ← Over.comp_left, congrArg Over.Hom.left h, baseChange_unit_left b G]
  have hmu : (mulBy A.toGrp, n).left ≫ j = j ≫ (mulBy G, n).left := by
    have h := congrArg (fun f : A.toGrp ⟶ Gₖ => f.hom.hom.left)
      (GroupScheme.multiplication_naturality e.hom (n : ℤ))
    change (mulBy A.toGrp, n).left ≫ e.hom.hom.hom.left =
      e.hom.hom.hom.left ≫ (mulBy Gₖ, n).left at h
    rw [← Category.assoc, h, Category.assoc, baseChange_mul_left, Category.assoc]
  have hpoint (v : TateLevel G sections n) :
      (onLevel (onGeneric e) n v).toMul.val.left ≫ j = b ≫ v.toMul.val.left := by
    have hi : e.inv.hom.hom.left ≫ e.hom.hom.hom.left = 𝟙 _ :=
      ((Grp.forget (Over Sₖ) ⋙ Over.forget Sₖ).mapIso e).inv_hom_id
    change ((baseChangeSectionHom b G v.toMul.val).left ≫ e.inv.hom.hom.left) ≫
      e.hom.hom.hom.left ≫ pullback.fst G.X.hom b = _
    rw [Category.assoc, ← Category.assoc e.inv.hom.hom.left, hi, Category.id_comp,
      baseChangeSectionHom_fst]
  obtain ⟨B, ⟨i⟩, ⟨F⟩, ⟨F₀⟩, ⟨C⟩⟩ := exists_toricWeilBundle P D lam j hj heu n hmu
  let hm : ε G ≫ (mulBy G, n) = ε G := MonObj.one_comp _
  let δ := sectionPairingScalar F C x
  let ρ := Units.map (b).appTop.hom.toMonoidHom
  let ρ₀ := Units.map (b₀).appTop.hom.toMonoidHom
  have hK (v : TateLevel G sections n) :
      ρ (δ v) =
        (β n pointsₖ (onLevel (onGeneric e) n x) (along n (onLevel (onGeneric e) n v))).toMul.val := by
    dsimp only [ρ, δ, sectionPairingScalar]
    rw [restrictPairingScalar hm (MonObj.one_comp (mulBy A.toGrp, n)) j hj.w heu hmu F C
      v.toMul.val x.toMul.val (onLevel (onGeneric e) n v).toMul.val (onLevel (onGeneric e) n x).toMul.val
      (levelPoint_comp_multiplication v) (levelPoint_comp_multiplication x)
      (levelPoint_comp_multiplication _) (levelPoint_comp_multiplication _) (hpoint v) (hpoint x)]
    exact pairingAut_scalar_eq_finiteWeilLevel P D lam n i _ _
      (onLevel (onGeneric e) n x) (onLevel (onGeneric e) n v)
  have hpow : δ y ^ n = 1 := by
    apply generic_units_injective W K
    change ρ (δ y ^ n) = ρ 1
    rw [map_pow, map_one, hK]
    exact (β n pointsₖ (onLevel (onGeneric e) n x)
      (along n (onLevel (onGeneric e) n y))).toMul.property
  have hzero : δ 0 = 1 := by
    apply generic_units_injective W K
    change ρ (δ 0) = ρ 1
    rw [map_one, hK, map_zero, map_zero, map_zero]
    rfl
  have hspecialEq : ρ₀ (δ y) = ρ₀ (δ 0) :=
    specialPairingScalar_eq_at_unit I E t n x y z hxz B F F₀ C
  have hδ : δ y = 1 := unit_eq_one_of_pow_and_special hn (δ y) hpow (by
    change ρ₀ (δ y) = 1
    rw [hspecialEq, hzero, map_one])
  apply TateTwist.toUnit_injective _ n
  change _ = (1 : Γ(Sₖ, ⊤)ˣ)
  exact (hK y).symm.trans (by rw [hδ, map_one])

end Langlands.AbelianScheme
