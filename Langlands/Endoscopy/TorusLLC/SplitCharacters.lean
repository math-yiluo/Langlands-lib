import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.GroupScheme.Torus.PointsTensor
import Langlands.GroupScheme.MultiplicativeRationalTopology

/-! # Continuous characters of split tori by evaluation on cocharacters -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover
open _root_.Opposite
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [TopologicalSpace F]

local notation "S" => Spec (CommRingCat.of F)
local notation "D" => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F F))

/-- Coordinates on the affine points of the multiplicative group. -/
def gmUnits : TorusPoints F (Gm S) ≃* Fˣ :=
  Gm.algebraPointsEquiv (R := CommRingCat.of F) F

theorem continuous_gmUnits : Continuous (gmUnits F) := by
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  exact Gm.continuous_affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F F)

theorem continuous_gmUnits_symm [IsTopologicalRing F] :
    Continuous (gmUnits F).symm := by
  let := (show IsSplitTorus (Gm S).toGrp from isSplitTorus_gm).isAffineHom
  let := isAffine_of_isAffineHom (Gm S).X.hom
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  let : TopologicalSpace (rationalPoints (Gm S).toGrp) := AlgebraicGeometry.PointTopology.rationalPointTopology F (Gm S).X
  let : TopologicalSpace (GroupScheme.affinePoints (Gm S).toGrp (CommAlgCat.of F F)) :=
    GroupScheme.affinePointsTopologicalSpace (Gm S).toGrp _
  have h := (rationalPointsAffineHomeomorph (Gm S).toGrp).continuous.comp
    (Gm.continuous_affinePointsEquiv_symm_rational (k := F))
  convert h using 1 <;> try rfl
  funext x
  apply (gmUnits F).injective
  rw [MulEquiv.apply_symm_apply]
  let p := (Gm.affinePointsEquiv (𝟙 S)).symm x
  have hp := (Gm.affinePointsEquiv (𝟙 S)).apply_symm_apply x
  refine hp.symm.trans ?_
  have he : (rationalPointsAffineHomeomorph (Gm S).toGrp p) =
      (AlgebraicGeometry.PointTopology.ringTestSelfIso F).hom ≫ p := by
    apply Over.OverMorphism.ext
    rw [rationalPointsAffineHomeomorph_left]
    change p.left = 𝟙 _ ≫ p.left
    rw [Category.id_comp]
  change Units.map _ (Gm.pointsEquiv S _ p) =
    Units.map _ (Gm.pointsEquiv S D (rationalPointsAffineHomeomorph (Gm S).toGrp p))
  rw [he, Gm.pointsEquiv_naturality]
  congr 1

variable {F} (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- A unit evaluated by a cocharacter on the affine point carrier. -/
def cocharacterPoint (ν : cocharacterLattice T) : Fˣ →* TorusPoints F T :=
  (pointsHom ν).toMonoidHom.comp (gmUnits F).symm.toMonoidHom

theorem continuous_cocharacterPoint [IsTopologicalRing F] (ν : cocharacterLattice T) :
    Continuous (cocharacterPoint T ν) :=
  (pointsHom ν).continuous.comp (continuous_gmUnits_symm F)

theorem cocharacterPoint_comp {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ U) (ν : cocharacterLattice T) (u : Fˣ) :
    cocharacterPoint U (ν ≫ f) u = pointsHom f (cocharacterPoint T ν u) :=
  comp_groupHom_comp (U := D) ((gmUnits F).symm u) ν f

theorem cocharacterPoint_add (ν ν₂ : cocharacterLattice T) (u : Fˣ) :
    cocharacterPoint T (ν + ν₂) u = cocharacterPoint T ν u * cocharacterPoint T ν₂ u :=
  comp_groupHom_add (U := D) ((gmUnits F).symm u) ν ν₂

/-- A choice of splitting gives finitely many continuous unit coordinates
whose cocharacter values multiply to the original point. -/
theorem split_points_prod (hT : IsSplitTorus T.toGrp) :
    ∃ (I : Type) (_ : Fintype I) (ν : I → cocharacterLattice T)
      (p : I → TorusPoints F T →ₜ* Fˣ), ∀ x : TorusPoints F T,
      x = ∏ i, cocharacterPoint T (ν i) (p i x) := by
  obtain ⟨I, _, ⟨e⟩⟩ := hT
  let := Fintype.ofFinite I
  let a : T ≅ splitTorus.commGroupScheme S I := CommGroupScheme.isoOfGroupIso e
  let π := fun i => a.hom ≫ splitTorus.proj S I i
  let ν := fun i => splitTorus.single S I i ≫ a.inv
  have hid : ∑ i, π i ≫ ν i = 𝟙 T := by
    simp only [π, ν, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, splitTorus.sum_proj_comp_single,
      Category.id_comp, Iso.hom_inv_id]
  let u : TorusPoints F (Gm S) →ₜ* Fˣ :=
    ⟨(gmUnits F).toMonoidHom, continuous_gmUnits F⟩
  refine ⟨I, inferInstance, ν, fun i => u.comp (pointsHom (π i)), fun x => ?_⟩
  have hx := comp_groupHom_sum (G := T) (H := T) (U := D) x Finset.univ (fun i => π i ≫ ν i)
  rw [hid] at hx
  change x ≫ 𝟙 T.X = _ at hx
  rw [Category.comp_id] at hx
  refine hx.trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [comp_groupHom_comp]
  change _ = pointsHom (ν i) ((gmUnits F).symm (gmUnits F (pointsHom (π i) x)))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem split_character_ext (hT : IsSplitTorus T.toGrp) {χ ψ : TorusPoints F T →ₜ* ℂˣ}
    (h : ∀ ν u, χ (cocharacterPoint T ν u) = ψ (cocharacterPoint T ν u)) : χ = ψ := by
  obtain ⟨I, _, ν, p, hp⟩ := split_points_prod T hT
  apply ContinuousMonoidHom.ext
  intro x
  rw [hp x, map_prod, map_prod]
  exact Finset.prod_congr rfl fun _ _ => h _ _

section Pairing

variable (b : cocharacterLattice T →+ Additive (Fˣ →ₜ* ℂˣ))

private def splitPairing :
    Additive (D ⟶ (Gm S).X) →ₗ[ULift.{0} ℤ] cocharacterLattice T →ₗ[ULift.{0} ℤ] Additive ℂˣ := by
  let B : Additive (D ⟶ (Gm S).X) →+ cocharacterLattice T →ₗ[ULift.{0} ℤ] Additive ℂˣ :=
    { toFun := fun x =>
        let C : cocharacterLattice T →+ Additive ℂˣ :=
          { toFun := fun ν => Additive.ofMul ((b ν).toMul (gmUnits F x.toMul))
            map_zero' := by rw [map_zero]; rfl
            map_add' := by intros; rw [map_add]; rfl }
        C.toIntLinearMap.restrictScalars (ULift.{0} ℤ)
      map_zero' := by
        apply LinearMap.ext
        intro ν
        change Additive.ofMul ((b ν).toMul (gmUnits F 1)) = Additive.ofMul 1
        rw [map_one, map_one]
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro ν
        change Additive.ofMul ((b ν).toMul (gmUnits F (x.toMul * y.toMul))) =
          Additive.ofMul ((b ν).toMul (gmUnits F x.toMul) * (b ν).toMul (gmUnits F y.toMul))
        rw [map_mul, map_mul] }
  refine { B with map_smul' := ?_ }
  intro r x
  apply LinearMap.ext
  intro ν
  let f := (b ν).toMul.toMonoidHom.comp (gmUnits F).toMonoidHom
  exact map_smul (f.toAdditive.toIntLinearMap.restrictScalars (ULift.{0} ℤ)) r x

variable (hT : IsSplitTorus T.toGrp)

set_option maxHeartbeats 600000 in
private def splitCharacterHom : TorusPoints F T →* ℂˣ :=
  let L := (TensorProduct.lift (splitPairing T b)).comp
    (TorusPointsTensor.tensorPointEquiv F T hT D).symm.toLinearMap
  { toFun := fun x => (L (Additive.ofMul x)).toMul
    map_one' := congrArg Additive.toMul (map_zero L)
    map_mul' := fun x y => congrArg Additive.toMul (map_add L (Additive.ofMul x) (Additive.ofMul y)) }

private theorem splitCharacterHom_apply (ν : cocharacterLattice T) (u : Fˣ) :
    splitCharacterHom T b hT (cocharacterPoint T ν u) = (b ν).toMul u := by
  let e := TorusPointsTensor.tensorPointEquiv F T hT D
  let x : Additive (D ⟶ (Gm S).X) := Additive.ofMul ((gmUnits F).symm u)
  change ((TensorProduct.lift (splitPairing T b)) (e.symm (e (x ⊗ₜ[ULift.{0} ℤ] ν)))).toMul = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
  change (b ν).toMul (gmUnits F ((gmUnits F).symm u)) = _
  rw [MulEquiv.apply_symm_apply]

/-- The unique continuous character restricting to `b` along cocharacters. -/
def splitCharacter : TorusPoints F T →ₜ* ℂˣ where
  toMonoidHom := splitCharacterHom T b hT
  continuous_toFun := by
    obtain ⟨I, _, ν, p, hp⟩ := split_points_prod T hT
    have h : ⇑(splitCharacterHom T b hT) = fun x => ∏ i, (b (ν i)).toMul (p i x) := by
      funext x
      conv => lhs; rw [hp x, map_prod]
      exact Finset.prod_congr rfl fun i _ => splitCharacterHom_apply T b hT _ _
    change Continuous (splitCharacterHom T b hT)
    rw [h]
    exact continuous_finsetProd _ fun i _ => (b (ν i)).toMul.continuous.comp (p i).continuous

@[simp] theorem splitCharacter_apply (ν : cocharacterLattice T) (u : Fˣ) :
    splitCharacter T b hT (cocharacterPoint T ν u) = (b ν).toMul u :=
  splitCharacterHom_apply T b hT ν u

end Pairing

/-- Restriction to all cocharacters of a torus defined over the base field. -/
def restrictCharacter [IsTopologicalRing F] (χ : TorusPoints F T →ₜ* ℂˣ) :
    cocharacterLattice T →+ Additive (Fˣ →ₜ* ℂˣ) where
  toFun ν := Additive.ofMul (χ.comp ⟨cocharacterPoint T ν, continuous_cocharacterPoint T ν⟩)
  map_zero' := by
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    intro u
    change χ (cocharacterPoint T 0 u) = 1
    have h : cocharacterPoint T 0 u = 1 :=
      comp_groupHom_zero (G := Gm S) (H := T) (U := D) ((gmUnits F).symm u)
    rw [h, map_one]
  map_add' ν ν₂ := by
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    intro u
    change χ (cocharacterPoint T (ν + ν₂) u) =
      χ (cocharacterPoint T ν u) * χ (cocharacterPoint T ν₂ u)
    rw [cocharacterPoint_add, map_mul]

-- Specify the two carriers for the pointwise addition on homomorphisms.
local instance characterMapsAdd : Add (cocharacterLattice T →+ Additive (Fˣ →ₜ* ℂˣ)) :=
  @AddMonoidHom.add (cocharacterLattice T) (Additive (Fˣ →ₜ* ℂˣ)) _ _

/-- For a split torus, restriction along cocharacters is an additive equivalence. -/
def splitCharacterEquiv [IsTopologicalRing F] (hT : IsSplitTorus T.toGrp) :
    Additive (TorusPoints F T →ₜ* ℂˣ) ≃+ (cocharacterLattice T →+ Additive (Fˣ →ₜ* ℂˣ)) where
  toFun χ := restrictCharacter T χ.toMul
  invFun b := Additive.ofMul (splitCharacter T b hT)
  left_inv χ := by
    apply Additive.toMul.injective
    exact split_character_ext T hT fun ν u => splitCharacter_apply T _ hT ν u
  right_inv b := by
    apply AddMonoidHom.ext
    intro ν
    apply Additive.toMul.injective
    exact ContinuousMonoidHom.ext fun u => splitCharacter_apply T b hT ν u
  map_add' _ _ := by
    apply AddMonoidHom.ext
    intro ν
    apply Additive.toMul.injective
    exact ContinuousMonoidHom.ext fun _ => rfl

theorem splitCharacterEquiv_apply [IsTopologicalRing F] (hT : IsSplitTorus T.toGrp)
    (χ : Additive (TorusPoints F T →ₜ* ℂˣ)) (ν : cocharacterLattice T) (u : Fˣ) :
    (splitCharacterEquiv T hT χ ν).toMul u = χ.toMul (cocharacterPoint T ν u) := rfl

theorem splitCharacterEquiv_symm_apply [IsTopologicalRing F] (hT : IsSplitTorus T.toGrp)
    (b : cocharacterLattice T →+ Additive (Fˣ →ₜ* ℂˣ)) :
    ((splitCharacterEquiv T hT).symm b).toMul = splitCharacter T b hT := rfl

end Langlands.Endoscopy.TorusLLC
