import Langlands.Geometry.Building.TameDescent.WeilRootRestriction
import Langlands.Geometry.Building.KPApartmentGaloisTransport
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.RootFiberTransitivity
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingGaloisReduction
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing

/-! # Galois orbits in the fibers of Weil root restriction -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

private local instance baseChangedAffine {k l : Type u} [Field k] [Field l] [Algebra k l]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k l G).X.hom :=
  MorphismProperty.baseChange_obj (P := @IsAffineHom) (baseMap k l) G.X inferInstance

private local instance baseChangedLocallyFiniteType {k l : Type u} [Field k] [Field l] [Algebra k l]
    (G : GroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType (baseChanged k l G).X.hom :=
  MorphismProperty.baseChange_obj (P := @LocallyOfFiniteType) (baseMap k l) G.X inferInstance

private theorem exists_galois_splittingField_over (k l : Type u) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] (Z : GroupScheme (Spec (CommRingCat.of k)))
    (hZ : IsTorus Z) :
    ∃ (m : Type u) (_ : Field m) (_ : Algebra k m) (_ : Algebra l m) (_ : IsScalarTower k l m),
      FiniteDimensional k m ∧ IsGalois k m ∧ IsSplitTorus (baseChanged k m Z) := by
  obtain ⟨e, _, _, _, _, he⟩ := torusFiniteGaloisSplitting l (baseChanged k l Z) hZ.baseChange
  let : Algebra k e := ((algebraMap l e).comp (algebraMap k l)).toAlgebra
  let : IsScalarTower k l e := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional k e := FiniteDimensional.trans k l e
  let : Algebra.IsSeparable k e := Algebra.IsSeparable.trans k l e
  obtain ⟨m, hm, hgal, ⟨φ⟩⟩ := exists_finite_galois_algHom k e
  let α := φ.comp (IsScalarTower.toAlgHom k l e)
  let : Algebra l m := α.toRingHom.toAlgebra
  let : IsScalarTower k l m := IsScalarTower.of_algebraMap_eq fun t => (α.commutes t).symm
  let : Algebra e m := φ.toRingHom.toAlgebra
  let : IsScalarTower l e m := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨m, inferInstance, inferInstance, inferInstance, inferInstance, hm, hgal,
    (IsSplitTorus.baseChange_fieldTower_iff k l m Z).2
      (he.baseChange_fieldTower l e m (baseChanged k l Z))⟩

section Tower

variable (k l m : Type u) [Field k] [Field l] [Field m]
  [Algebra k l] [Algebra k m] [Algebra l m] [IsScalarTower k l m]

local notation "bₗ" => baseMap k l
local notation "bₘ" => baseMap k m
local notation "d" => baseMap l m
local notation "hc" => baseMap_tower k l m
local notation "Bₗ" => GroupScheme.baseChange bₗ
local notation "Bₘ" => GroupScheme.baseChange bₘ
local notation "D" => GroupScheme.baseChange d
local notation "Cₗ" => CommGroupScheme.baseChange bₗ
local notation "Cₘ" => CommGroupScheme.baseChange bₘ
local notation "E" => CommGroupScheme.baseChange d
local notation "e" => fun T => StarActionFiniteStage.towerIsoOf bₗ d T bₘ hc
local notation "eG" => fun G => StarActionFiniteStage.groupTowerIsoOf bₗ d bₘ hc G

private theorem towerIsoOf_groupHom {X Y Z : Scheme.{u}} (b : Y ⟶ X) (c : Z ⟶ Y)
    (d₀ : Z ⟶ X) (h : c ≫ b = d₀) (T : CommGroupScheme X) :
    CommGroupScheme.groupHom (StarActionFiniteStage.towerIsoOf b c T d₀ h).hom =
      (StarActionFiniteStage.groupTowerIsoOf b c d₀ h T.toGrp).hom := by
  subst d₀
  simp only [StarActionFiniteStage.towerIsoOf, StarActionFiniteStage.groupTowerIsoOf,
    eqToIso_refl, Iso.refl_trans, StarActionFiniteStage.groupHom_towerIso_hom]

private theorem towerIsoOf_inv_fst {X Y Z : Scheme.{u}} (b : Y ⟶ X) (c : Z ⟶ Y)
    (d₀ : Z ⟶ X) (h : c ≫ b = d₀) (A : CommGroupScheme X) :
    CommGroupScheme.hom (StarActionFiniteStage.towerIsoOf b c A d₀ h).inv ≫
        pullback.fst A.X.hom d₀ =
      pullback.fst (pullback.snd A.X.hom b) c ≫ pullback.fst A.X.hom b := by
  subst d₀
  rw [StarActionFiniteStage.towerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact GroupScheme.baseChangeCompIso_inv_fst b c A.toGrp

private theorem towerIso_naturality {T Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : T ⟶ Z) :
    (Cₘ).map f ≫ ((e) Z).hom = ((e) T).hom ≫ (E).map ((Cₗ).map f) := by
  apply Additive.toMul.injective
  change (Bₘ).map (CommGroupScheme.groupHom f) ≫ CommGroupScheme.groupHom ((e) Z).hom =
    CommGroupScheme.groupHom ((e) T).hom ≫ (D).map ((Bₗ).map (CommGroupScheme.groupHom f))
  rw [towerIsoOf_groupHom]
  exact StarActionFiniteStage.towerIsoOf_square bₗ d T bₘ hc (CommGroupScheme.groupHom f)

private theorem towerIso_inv_map_rationalExtend
    (Z : CommGroupScheme (Spec (CommRingCat.of k)))
    (x : rationalPoints ((Cₗ).obj Z).toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom ((e) Z).inv)
        (rationalExtend l m ((Cₗ).obj Z).toGrp x) = relativeRationalExtend k l m Z.toGrp x := by
  let A := Z.toGrp
  apply (baseChangeCoeffEquiv k m A).injective
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_left]
  change ((rationalExtend l m (baseChanged k l A) x).left ≫ CommGroupScheme.hom ((e) Z).inv) ≫
    pullback.fst A.X.hom bₘ = _
  rw [Category.assoc, towerIsoOf_inv_fst, ← Category.assoc]
  calc
    _ = (d ≫ x.left) ≫ pullback.fst A.X.hom bₗ :=
      congrArg (fun p : Spec (CommRingCat.of m) ⟶ (baseChanged k l A).X.left =>
        p ≫ pullback.fst A.X.hom bₗ) (rationalExtend_fst l m (baseChanged k l A) x)
    _ = _ := (Category.assoc _ _ _).trans (relativeRationalExtend_fst k l m A x).symm

private theorem rationalPoints_map_iso_of_inv {a : Type u} [Field a]
    {A B : CommGroupScheme (Spec (CommRingCat.of a))}
    (i : A ≅ B) {x : rationalPoints A.toGrp} {y : rationalPoints B.toGrp}
    (h : rationalPoints.map (CommGroupScheme.groupHom i.inv) y = x) :
    rationalPoints.map (CommGroupScheme.groupHom i.hom) x = y := by
  have hid : CommGroupScheme.groupHom i.inv ≫ CommGroupScheme.groupHom i.hom =
      𝟙 B.toGrp := congrArg (fun f : B ⟶ B => CommGroupScheme.groupHom f) i.inv_hom_id
  rw [← h, ← rationalPoints.map_comp_apply, hid]
  exact Category.comp_id y

private theorem towerCharacter_restrict
    {S T Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (s : S ⟶ Z) (f : S ⟶ T) (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (hf : (Cₗ).map f ≫ v = (Cₗ).map s)
    (b : characterLattice T) (β : characterLattice ((E).obj ((Cₗ).obj Z)))
    (hres : (E).map v ≫ β = characterLattice.baseChange d ((Cₗ).obj T)
      (characterLattice.baseChange bₗ T b)) :
    (Cₘ).map s ≫ (((e) Z).hom ≫ β) = characterLattice.baseChange bₘ S (f ≫ b) := by
  rw [← Category.assoc, towerIso_naturality k l m s, Category.assoc, ← hf,
    Functor.map_comp, Category.assoc, hres, ← characterLattice.baseChange_precomp,
    ← characterLattice.baseChange_precomp]
  exact StarActionFiniteStage.towerCharacterOf_baseChange bₗ d bₘ hc S (f ≫ b)

private theorem rationalCharacterEval_baseChange_comp
    {a b : Type u} [Field a] [Field b] [Algebra a b]
    {A B : CommGroupScheme (Spec (CommRingCat.of a))}
    (f : A ⟶ B) (χ : characterLattice ((CommGroupScheme.baseChange (baseMap a b)).obj B))
    (ψ : characterLattice A)
    (h : (CommGroupScheme.baseChange (baseMap a b)).map f ≫ χ =
      characterLattice.baseChange (baseMap a b) A ψ)
    (x : rationalPoints A.toGrp) :
    rationalCharacterEval χ (rationalExtend a b B.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom f) x)) =
      Units.map (algebraMap a b).toMonoidHom (rationalCharacterEval ψ x) := by
  let g : A.toGrp ⟶ B.toGrp := CommGroupScheme.groupHom f
  let g' : baseChanged a b A.toGrp ⟶ baseChanged a b B.toGrp :=
    (GroupScheme.baseChange (baseMap a b)).map g
  let χG : rationalCharacters (baseChanged a b B.toGrp) := χ
  let ψG : rationalCharacters A.toGrp := ψ
  have hG : characterRestrict g' χG = rationalCharacters.baseChange (baseMap a b) ψG := h
  let y := rationalExtend a b A.toGrp x
  calc
    rationalCharacterEval χG (rationalExtend a b B.toGrp (rationalPoints.map g x)) =
        rationalCharacterEval χG (rationalPoints.map g' y) :=
      congrArg (rationalCharacterEval χG) (rationalExtend_map a b g x)
    _ = rationalCharacterEval (characterRestrict g' χG) y :=
      (rationalCharacterEval_characterRestrict g' χG y).symm
    _ = rationalCharacterEval (rationalCharacters.baseChange (baseMap a b) ψG) y :=
      congrArg (fun char => rationalCharacterEval char y) hG
    _ = _ := rationalCharacterEval_extend a b A.toGrp ψG x

private theorem rationalCharacterEval_comp_of_point_eq {a : Type u} [Field a]
    {A B : CommGroupScheme (Spec (CommRingCat.of a))}
    (g : A ⟶ B) (χ : characterLattice B) (ψ : characterLattice A) (hψ : ψ = g ≫ χ)
    (x : rationalPoints A.toGrp)
    {y : rationalPoints B.toGrp} (h : rationalPoints.map (CommGroupScheme.groupHom g) x = y) :
    rationalCharacterEval ψ x = rationalCharacterEval χ y := by
  subst hψ
  exact (rationalCharacterEval_characterRestrict (CommGroupScheme.groupHom g) χ x).trans
    (congrArg (rationalCharacterEval χ) h)

private theorem towerIso_map_relativeRationalExtend
    (Z : CommGroupScheme (Spec (CommRingCat.of k)))
    (x : rationalPoints ((Cₗ).obj Z).toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom ((e) Z).hom)
        (relativeRationalExtend k l m Z.toGrp x) =
      rationalExtend l m ((Cₗ).obj Z).toGrp x :=
  rationalPoints_map_iso_of_inv ((e) Z) (towerIso_inv_map_rationalExtend k l m Z x)

private theorem rationalCharacterEval_towerCharacter
    (Z : CommGroupScheme (Spec (CommRingCat.of k)))
    (β : characterLattice ((E).obj ((Cₗ).obj Z))) (χ : characterLattice ((Cₘ).obj Z))
    (hχ : χ = ((e) Z).hom ≫ β) (x : rationalPoints ((Cₗ).obj Z).toGrp) :
    rationalCharacterEval χ (relativeRationalExtend k l m Z.toGrp x) =
      rationalCharacterEval β (rationalExtend l m ((Cₗ).obj Z).toGrp x) :=
  rationalCharacterEval_comp_of_point_eq ((e) Z).hom β χ hχ _
    (towerIso_map_relativeRationalExtend k l m Z x)

private theorem towerRoot_mem
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (j : Z.toGrp ⟶ G) (β : characterLattice ((E).obj ((Cₗ).obj Z)))
    (hβ : β ∈ roots ((D).map ((Bₗ).map j))) :
    ((e) Z).hom ≫ β ∈ roots ((Bₘ).map j) := by
  have hsquare := StarActionFiniteStage.towerIsoOf_square bₗ d Z bₘ hc j
  apply (roots_mem_of_transport_iff ((e) Z) ((eG) G) hsquare _).mp
  simpa only [characterLattice.congr_apply, Iso.inv_hom_id_assoc] using hβ

private theorem units_map_tower (x : kˣ) :
    Units.map (algebraMap l m).toMonoidHom (Units.map (algebraMap k l).toMonoidHom x) =
      Units.map (algebraMap k m).toMonoidHom x :=
  Units.ext (IsScalarTower.algebraMap_apply k l m (x : k)).symm

private theorem units_eq_map_tower {x : kˣ} {y : lˣ} {z : mˣ}
    (h₁ : z = Units.map (algebraMap l m).toMonoidHom y)
    (h₂ : y = Units.map (algebraMap k l).toMonoidHom x) :
    z = Units.map (algebraMap k m).toMonoidHom x := by
  rw [h₁, h₂, units_map_tower]

private theorem rationalCharacterEval_towerFactor
    {T Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (ψ : characterLattice ((Cₗ).obj T)) (β : characterLattice ((E).obj ((Cₗ).obj Z)))
    (hres : (E).map v ≫ β = characterLattice.baseChange d ((Cₗ).obj T) ψ)
    (χ : characterLattice ((Cₘ).obj Z)) (hχ : χ = ((e) Z).hom ≫ β)
    (x : rationalPoints ((Cₗ).obj T).toGrp) :
    rationalCharacterEval χ (relativeRationalExtend k l m Z.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom v) x)) =
      Units.map (algebraMap l m).toMonoidHom (rationalCharacterEval ψ x) := by
  let y : rationalPoints ((Cₗ).obj Z).toGrp := rationalPoints.map (CommGroupScheme.groupHom v) x
  have h₁ := rationalCharacterEval_towerCharacter k l m Z β χ hχ y
  have h₂ := rationalCharacterEval_baseChange_comp (A := (Cₗ).obj T) (B := (Cₗ).obj Z)
    v β ψ hres x
  exact h₁.trans h₂

private theorem rationalCharacterEval_latticeExtend
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (b : characterLattice T)
    (a : rationalPoints T.toGrp) :
    rationalCharacterEval (characterLattice.baseChange bₗ T b) (rationalExtend k l T.toGrp a) =
      Units.map (algebraMap k l).toMonoidHom (rationalCharacterEval b a) :=
  rationalCharacterEval_extend k l T.toGrp b a

private def WeilRootLiftEvalEq
    {T Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z) (b : characterLattice T)
    (χ : characterLattice ((Cₘ).obj Z)) : Prop :=
  ∀ a : rationalPoints T.toGrp,
    rationalCharacterEval χ (relativeRationalExtend k l m Z.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom v) (rationalExtend k l T.toGrp a))) =
      Units.map (algebraMap k m).toMonoidHom (rationalCharacterEval b a)

private theorem rationalCharacterEval_of_towerRestriction
    {T Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z) (b : characterLattice T)
    (β : characterLattice ((E).obj ((Cₗ).obj Z)))
    (hres : (E).map v ≫ β = characterLattice.baseChange d ((Cₗ).obj T)
      (characterLattice.baseChange bₗ T b))
    (χ : characterLattice ((Cₘ).obj Z)) (hχ : χ = ((e) Z).hom ≫ β) :
    WeilRootLiftEvalEq k l m v b χ := by
  intro a
  exact units_eq_map_tower k l m
    (rationalCharacterEval_towerFactor k l m (T := T) (Z := Z) v
      (characterLattice.baseChange bₗ T b) β hres χ hχ (rationalExtend k l T.toGrp a))
    (rationalCharacterEval_latticeExtend k l T b a)

variable [FiniteDimensional k l]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S T Z : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "Gₗ" => baseChanged k l G
local notation "H" => weilRestriction k l Gₗ
local notation "ev" => weilEvaluation k l Gₗ

private theorem exists_iteratedWeilRootLift (hT : IsSplitTorus T.toGrp)
    (hZ : IsSplitTorus (baseChanged k m Z.toGrp))
    (w : T.toGrp ⟶ H) (j : Z.toGrp ⟶ G)
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (hv : CommGroupScheme.groupHom v ≫ (Bₗ).map j = (Bₗ).map w ≫ ev)
    (b : characterLattice T) (hb : b ∈ roots w) :
    ∃ β ∈ roots ((D).map ((Bₗ).map j)),
      (E).map v ≫ β = characterLattice.baseChange d ((Cₗ).obj T)
        (characterLattice.baseChange bₗ T b) := by
  let bL := characterLattice.baseChange bₗ T b
  have hbL : bL ∈ roots (CommGroupScheme.groupHom v ≫ (Bₗ).map j) := by
    rw [hv]
    exact (AffineWeil.mem_roots_weil_iff k l Gₗ w hT b).mp hb
  have hZI : IsSplitTorus (baseChanged l m (baseChanged k l Z.toGrp)) :=
    (IsSplitTorus.iso_iff ((eG) Z.toGrp)).mp hZ
  exact ((mem_roots_iff_exists_splittingField_restriction
    (K := m) (hT.baseChange bₗ) hZI v ((Bₗ).map j) bL).mp hbL).2

private structure IsWeilRootLift
    (j : Z.toGrp ⟶ G) (s : S ⟶ Z) (f : S ⟶ T) (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (b : characterLattice T) (β : characterLattice ((Cₘ).obj Z)) : Prop where
  mem_roots : β ∈ roots ((Bₘ).map j)
  restrict_eq : (Cₘ).map s ≫ β = characterLattice.baseChange bₘ S (f ≫ b)
  eval_eq : WeilRootLiftEvalEq k l m v b β

omit [FiniteDimensional k l] [LocallyOfFiniteType G.X.hom] in
private theorem isWeilRootLift_of_iterated
    (j : Z.toGrp ⟶ G) (s : S ⟶ Z) (f : S ⟶ T) (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (hf : (Cₗ).map f ≫ v = (Cₗ).map s) (b : characterLattice T)
    (β : characterLattice ((E).obj ((Cₗ).obj Z))) (hβ : β ∈ roots ((D).map ((Bₗ).map j)))
    (hres : (E).map v ≫ β = characterLattice.baseChange d ((Cₗ).obj T)
      (characterLattice.baseChange bₗ T b)) :
    IsWeilRootLift k l m j s f v b (((e) Z).hom ≫ β) where
  mem_roots := towerRoot_mem k l m (G := G) (Z := Z) j β hβ
  restrict_eq := towerCharacter_restrict k l m (S := S) (T := T) (Z := Z) s f v hf b β hres
  eval_eq := rationalCharacterEval_of_towerRestriction k l m (T := T) (Z := Z) v b β hres _ rfl

private theorem exists_weilRootLift (hT : IsSplitTorus T.toGrp)
    (hZ : IsSplitTorus (baseChanged k m Z.toGrp))
    (w : T.toGrp ⟶ H) (j : Z.toGrp ⟶ G) (s : S ⟶ Z) (f : S ⟶ T)
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (hv : CommGroupScheme.groupHom v ≫ (Bₗ).map j = (Bₗ).map w ≫ ev)
    (hf : (Cₗ).map f ≫ v = (Cₗ).map s) (b : characterLattice T) (hb : b ∈ roots w) :
    ∃ β, IsWeilRootLift k l m j s f v b β := by
  obtain ⟨β, hβ, hres⟩ := exists_iteratedWeilRootLift k l m hT hZ w j v hv b hb
  exact ⟨((e) Z).hom ≫ β, isWeilRootLift_of_iterated k l m j s f v hf b β hβ hres⟩

end Tower

section Fibers

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  [IsGalois k l] [Infinite k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T Z : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "bₗ" => baseMap k l
local notation "Bₗ" => GroupScheme.baseChange bₗ
local notation "Cₗ" => CommGroupScheme.baseChange bₗ
local notation "Gₗ" => baseChanged k l G
local notation "H" => weilRestriction k l Gₗ
local notation "ev" => weilEvaluation k l Gₗ

omit [IsGalois k l] [Infinite k] in
private theorem weilEvaluation_torusPoint_action
    (w : T.toGrp ⟶ H) (j : Z.toGrp ⟶ G) (hj : IsClosedSubgroup j)
    (v : (Cₗ).obj T ⟶ (Cₗ).obj Z)
    (hv : CommGroupScheme.groupHom v ≫ (Bₗ).map j = (Bₗ).map w ≫ ev)
    (θ : (l ≃ₐ[k] l) →* Aut H)
    (hθ : ∀ (σ : l ≃ₐ[k] l) (y : rationalPoints H),
      weilRationalPointsEquiv k l Gₗ (rationalPoints.map (θ σ).asIso.hom y) =
        rationalConjugate k l G σ (weilRationalPointsEquiv k l Gₗ y))
    (u : (l ≃ₐ[k] l) → (T ⟶ T))
    (hu : ∀ σ, CommGroupScheme.groupHom (u σ) ≫ w = w ≫ (θ σ).asIso.hom)
    (σ : l ≃ₐ[k] l) (a : rationalPoints T.toGrp) :
    let p := fun x : rationalPoints T.toGrp =>
      rationalPoints.map (CommGroupScheme.groupHom v) (rationalExtend k l T.toGrp x)
    rationalConjugate k l Z.toGrp σ (p a) = p (rationalPoints.map (CommGroupScheme.groupHom (u σ)) a) := by
  let vG : baseChanged k l T.toGrp ⟶ baseChanged k l Z.toGrp :=
    CommGroupScheme.groupHom v
  let jL : baseChanged k l Z.toGrp ⟶ baseChanged k l G := (Bₗ).map j
  have hvG : vG ≫ jL = (Bₗ).map w ≫ ev := hv
  let p := fun x : rationalPoints T.toGrp =>
    rationalPoints.map vG (rationalExtend k l T.toGrp x)
  have he (x : rationalPoints T.toGrp) : rationalPoints.map jL (p x) =
      weilRationalPointsEquiv k l Gₗ (rationalPoints.map w x) := by
    change rationalPoints.map jL (rationalPoints.map vG (rationalExtend k l T.toGrp x)) = _
    rw [← rationalPoints.map_comp_apply vG jL, hvG, rationalPoints.map_comp_apply,
      ← rationalExtend_map k l w x, weilEvaluation_rationalExtend_of_isAffine]
  let : Mono jL.hom.hom := IsClosedSubgroup.mono_overHom (i := jL) (hj.baseChange bₗ)
  change rationalConjugate k l Z.toGrp σ (p a) = p (rationalPoints.map (CommGroupScheme.groupHom (u σ)) a)
  apply (cancel_mono jL.hom.hom).mp
  change rationalPoints.map jL (rationalConjugate k l Z.toGrp σ (p a)) =
    rationalPoints.map jL (p (rationalPoints.map (CommGroupScheme.groupHom (u σ)) a))
  calc
    _ = rationalConjugate k l G σ (rationalPoints.map jL (p a)) :=
      (rationalConjugate_map k l j σ (p a)).symm
    _ = weilRationalPointsEquiv k l Gₗ
        (rationalPoints.map (θ σ).asIso.hom (rationalPoints.map w a)) :=
      (congrArg (rationalConjugate k l G σ) (he a)).trans (hθ σ _).symm
    _ = weilRationalPointsEquiv k l Gₗ
        (rationalPoints.map w (rationalPoints.map (CommGroupScheme.groupHom (u σ)) a)) := by
      rw [← rationalPoints.map_comp_apply w (θ σ).asIso.hom, ← hu σ,
        rationalPoints.map_comp_apply]
    _ = _ := (he _).symm

/-- Two Weil roots with the same restriction to the original maximal split torus
are conjugate by precomposition with an induced torus action. -/
def WeilRootFiberStatement : Prop :=
  have := ‹Infinite k›;
  have := ‹IsGalois k l›;
  IsConnectedReductive G → IsTorus Z.toGrp →
  ∀ (w : T.toGrp ⟶ H), IsSplitTorus T.toGrp →
    ∀ (j : Z.toGrp ⟶ G) (s : S ⟶ Z) (f : S ⟶ T),
      IsClosedSubgroup j → IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ j) →
      (torusCentralizer (CommGroupScheme.groupHom s ≫ j)).IsRepresentedBy j →
    ∀ (v : (Cₗ).obj T ⟶ (Cₗ).obj Z),
      CommGroupScheme.groupHom v ≫ (Bₗ).map j = (Bₗ).map w ≫ ev →
      (Cₗ).map f ≫ v = (Cₗ).map s →
    ∀ (θ : (l ≃ₐ[k] l) →* Aut H),
      (∀ (σ : l ≃ₐ[k] l) (y : rationalPoints H),
        weilRationalPointsEquiv k l Gₗ (rationalPoints.map (θ σ).asIso.hom y) =
          rationalConjugate k l G σ (weilRationalPointsEquiv k l Gₗ y)) →
    ∀ (u : (l ≃ₐ[k] l) → (T ⟶ T)),
      (∀ σ, CommGroupScheme.groupHom (u σ) ≫ w = w ≫ (θ σ).asIso.hom) →
    ∀ b ∈ roots w, ∀ b' ∈ roots w, f ≫ b = f ≫ b' → ∃ σ, b' = u σ ≫ b

attribute [local instance] rootsGaloisAction

set_option maxHeartbeats 800000 in
theorem weilRoots_fiber_transitive :
    WeilRootFiberStatement k l (G := G) (S := S) (T := T) (Z := Z) := by
  intro hG hZ w hT j s f hj hs hcent v hv hf θ hθ u hu b hb b' hb' hsame
  let : Smooth Z.toGrp.X.hom := hZ.smooth
  let : IsAffineHom Z.toGrp.X.hom := hj.isAffineHom
  let : IsAffine Z.toGrp.X.left := isAffine_of_isAffineHom Z.toGrp.X.hom
  let : LocallyOfFiniteType Z.toGrp.X.hom := inferInstance
  obtain ⟨m, _, _, _, _, _, _, hm⟩ := exists_galois_splittingField_over k l Z.toGrp hZ
  let bm := baseMap k m
  let jm := (GroupScheme.baseChange bm).map j
  let Zm := (CommGroupScheme.baseChange bm).obj Z
  have hself : torusCentralizer j = SubgroupFunctor.range j :=
    le_antisymm ((torusCentralizer_le_of_factor j (CommGroupScheme.groupHom s ≫ j)
      (CommGroupScheme.groupHom s) rfl).trans hcent.2.ge) (range_le_torusCentralizer j)
  have hmax : IsMaximalTorus (T := Zm) jm :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq m hZ hj hself
  have hGM := connectedReductiveFieldExtensionStatement k m G hG
  obtain ⟨I, _, P, hP, _⟩ := rootDatumExistence m (baseChanged k m G) hGM Zm hm jm hmax
  obtain ⟨c, hc, hres, evβ⟩ := exists_weilRootLift k l m hT hm w j s f v hv hf b hb
  obtain ⟨c', hc', hres', evβ'⟩ := exists_weilRootLift k l m hT hm w j s f v hv hf b' hb'
  unfold WeilRootLiftEvalEq at evβ evβ'
  let β : roots (T := Zm) jm := ⟨c, hc⟩
  let β' : roots (T := Zm) jm := ⟨c', hc'⟩
  have hβ : β ∈ rootRestrictionFiber k m j s (f ≫ b) := hres
  have hβ' : β' ∈ rootRestrictionFiber k m j s (f ≫ b') := hres'
  rw [← hsame] at hβ'
  have horbit := rootOrbit_eq_restrictionFiber_of_torusCentralizer k m s j hs hj hcent hm hP
    (f ≫ b) hβ'
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp (horbit.symm ▸ hβ)
  let σ := τ.restrictNormal l
  refine ⟨σ, (characterLattice.baseChangeEquiv bm T hT).injective ?_⟩
  apply RationalCharacterSeparation.rationalCharacters_ext_of_isSplitTorus k m T.toGrp
    (hT.baseChange bm)
  intro a
  let p := fun x : rationalPoints T.toGrp =>
    rationalPoints.map (CommGroupScheme.groupHom v) (rationalExtend k l T.toGrp x)
  let q := relativeRationalExtend k l m Z.toGrp
  let a' := rationalPoints.map (CommGroupScheme.groupHom (u σ)) a
  have hpoint : rationalConjugate k m Z.toGrp τ (q (p a)) = q (p a') := by
    rw [← relativeRationalExtend_rationalConjugate]
    exact congrArg q (weilEvaluation_torusPoint_action k l w j hj v hv θ hθ u hu σ a)
  have hchar : rationalCharacters.galoisRepresentation k m Z.toGrp τ β'.val = β.val :=
    (rootsGaloisAction_coe k m j τ β').symm.trans (congrArg Subtype.val hτ)
  have he := rationalCharacterEval_rationalConjugate_of_eq k m Z.toGrp τ β.val β'.val hchar (q (p a))
  change rationalCharacterEval β.val (rationalConjugate k m Z.toGrp τ (q (p a))) = _ at he
  rw [hpoint] at he
  change rationalCharacterEval β.val (q (p a')) =
    Units.map τ.toMonoidHom (rationalCharacterEval β'.val (q (p a))) at he
  change rationalCharacterEval c (q (p a')) =
    Units.map τ.toMonoidHom (rationalCharacterEval c' (q (p a))) at he
  rw [evβ a', evβ' a] at he
  have hbase (x : kˣ) : Units.map τ.toMonoidHom (Units.map (algebraMap k m).toMonoidHom x) =
      Units.map (algebraMap k m).toMonoidHom x := Units.ext (τ.commutes x)
  rw [hbase] at he
  change rationalCharacterEval (rationalCharacters.baseChange bm b') (rationalExtend k m T.toGrp a) =
    rationalCharacterEval (rationalCharacters.baseChange bm
      (characterRestrict (CommGroupScheme.groupHom (u σ)) b)) (rationalExtend k m T.toGrp a)
  rw [rationalCharacterEval_extend, rationalCharacterEval_extend, rationalCharacterEval_characterRestrict]
  exact he.symm

end Fibers

end Langlands.Geometry.Building
