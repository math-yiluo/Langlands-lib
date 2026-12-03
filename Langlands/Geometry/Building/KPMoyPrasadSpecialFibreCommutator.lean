import Langlands.Geometry.Building.KPMoyPrasadSpecialFibreActions

/-! # The tangent commutator on the special-fibre Moy–Prasad Lie quotient -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Matrix NNReal ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.ParahoricBuildingData

/-- If a morphism `c : T × U ⟶ V` composed with `j : V ⟶ U` is the map
`(g, v) ↦ (g · v) v⁻¹` and `c(g, 1) = 1`, then after base change to a field, for every
point `g` of `T` and every tangent vector `X` of `U`, the difference `Ad(g) X - X` is the
image of a tangent vector of `V`. -/
private theorem targetMap_eq_differential_sub_of_commutator
    {k : Type u} [Field k] {S : Scheme.{u}} (b : Spec (CommRingCat.of k) ⟶ S)
    {H T U V : GroupScheme S}
    (i : T ⟶ H) (j : V ⟶ U) (a : AutomorphicAction H U)
    (c : T.X ⊗ U.X ⟶ V.X)
    (hc : c ≫ j.hom.hom =
      a.act (fst T.X U.X ≫ i.hom.hom) (snd T.X U.X) * (snd T.X U.X)⁻¹)
    (h1 : lift (𝟙 T.X) (1 : T.X ⟶ U.X) ≫ c = 1)
    [IsAffineHom ((GroupScheme.baseChange b).obj U).X.hom]
    [IsAffineHom ((GroupScheme.baseChange b).obj V).X.hom]
    (A : CommAlgCat.{u} (CommRingCat.of k))
    (g : ((GroupScheme.baseChange b).obj T).affinePoints A)
    (X : Additive (lieKernel ((GroupScheme.baseChange b).obj U) A)) :
    ∃ Y : Additive (lieKernel ((GroupScheme.baseChange b).obj V) A),
      Lie.targetMapLinear ((GroupScheme.baseChange b).map j) A Y =
        (a.baseChange b).differential (g ≫ ((GroupScheme.baseChange b).map i).hom.hom) X - X := by
  have hc' {W : Over S} (g : W ⟶ T.X) (v : W ⟶ U.X) :
      (lift g v ≫ c) ≫ j.hom.hom = a.act (g ≫ i.hom.hom) v * v⁻¹ := by
    rw [Category.assoc, hc, MonObj.comp_mul, GrpObj.comp_inv, a.naturality, lift_fst_assoc,
      lift_snd]
  have h1' {W : Over S} (g : W ⟶ T.X) : lift g (1 : W ⟶ U.X) ≫ c = 1 := by
    calc lift g (1 : W ⟶ U.X) ≫ c = g ≫ (lift (𝟙 T.X) (1 : T.X ⟶ U.X) ≫ c) := by
          rw [comp_lift_assoc, Category.comp_id, MonObj.comp_one]
      _ = 1 := by rw [h1, MonObj.comp_one]
  let E := GroupScheme.baseChange b
  let T' := E.obj T
  let U' := E.obj U
  let V' := E.obj V
  let H' := E.obj H
  let D := (algSpec (CommRingCat.of k)).obj (Opposite.op (.of (CommRingCat.of k) (DualNumber A)))
  let W := (algSpec (CommRingCat.of k)).obj (Opposite.op A)
  let p : W ⟶ D := (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of k) A A)).op
  let gD : D ⟶ T'.X := Lie.constant T' g
  let y : D ⟶ V'.X := (baseChangePointsEquiv b V D).symm
    (lift (baseChangePointsEquiv b T D gD) (baseChangePointsEquiv b U D X.toMul.val) ≫ c)
  have hy : Lie.reduction V' y = 1 := by
    change p ≫ y = 1
    apply (baseChangePointsEquiv b V W).injective
    rw [baseChangePointsEquiv_naturality, map_one]
    dsimp only [y]
    rw [MulEquiv.apply_symm_apply, ← Category.assoc, comp_lift,
      ← baseChangePointsEquiv_naturality, ← baseChangePointsEquiv_naturality]
    have hx : p ≫ X.toMul.val = 1 := X.toMul.property
    rw [hx, map_one, h1']
  refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change y ≫ (E.map j).hom.hom =
    (a.baseChange b).act (Lie.constant H' (g ≫ (E.map i).hom.hom)) X.toMul.val * X.toMul.val⁻¹
  have hg : Lie.constant H' (g ≫ (E.map i).hom.hom) = gD ≫ (E.map i).hom.hom := by
    change _ ≫ g ≫ (E.map i).hom.hom = (_ ≫ g) ≫ (E.map i).hom.hom
    rw [Category.assoc]
  apply (baseChangePointsEquiv b U D).injective
  rw [hg, baseChangePointsEquiv_comp, map_mul, map_inv, AutomorphicAction.baseChangePointsEquiv_act,
    baseChangePointsEquiv_comp]
  dsimp only [y]
  rw [MulEquiv.apply_symm_apply, hc']

set_option synthInstance.maxHeartbeats 200000 in
/-- Let `ρ` be the finite-coordinate differential of an action `a`, and let `q` be a quotient
of `ρ` by a subspace containing the image of the tangent map of `f : V ⟶ U`. If a point `u`
over `A` satisfies `Ad(u) X - X ∈ df(Lie V ⊗ A)` for every `X`, then `u` acts trivially on
the quotient. -/
private theorem quotient_affineMatrix_eq_one
    {k : Type u} [Field k] {H U V : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom U.X.hom] [IsAffineHom V.X.hom] [IsAffine H.X.left]
    {m n : ℕ} (a : AutomorphicAction H U) (cU : Lie.FiniteCoordinates U m)
    (cV : Lie.FiniteCoordinates V n) (f : V ⟶ U)
    {ρ : MatrixRepresentation H (Fin m)} (hρ : ρ = a.finiteRepresentation cU)
    {W : Submodule k (Fin m → k)}
    (hW : LinearMap.range (cV.targetMatrix cU f (.of (CommRingCat.of k) k)).mulVecLin ≤ W)
    (q : MatrixRepresentation.QuotientRepresentation ρ W)
    (A : CommAlgCat.{u} (CommRingCat.of k)) (u : H.affinePoints A)
    (hu : ∀ X : Additive (lieKernel U A), ∃ Y : Additive (lieKernel V A),
      Lie.targetMapLinear f A Y = a.differential u X - X) :
    q.representation.affineMatrix A u = 1 := by
  subst hρ
  have hpC : q.projection * cV.targetMatrix cU f (.of (CommRingCat.of k) k) = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    change (cV.targetMatrix cU f (.of (CommRingCat.of k) k)).mulVecLin v ∈
      LinearMap.ker q.projection.mulVecLin
    rw [q.ker_projection]
    exact hW ⟨v, rfl⟩
  have hpCA : q.projection.map (algebraMap k A) * cV.targetMatrix cU f A = 0 := by
    rw [← Lie.FiniteCoordinates.targetMatrix_map, ← Matrix.map_mul, hpC,
      Matrix.map_zero _ (map_zero _)]
  have hvec (X : Additive (lieKernel U A)) :
      (q.representation.affineMatrix A u : Matrix _ _ A) *ᵥ
          (q.projection.map (algebraMap k A) *ᵥ cU.equiv A X) =
        q.projection.map (algebraMap k A) *ᵥ cU.equiv A X := by
    obtain ⟨Y, hY⟩ := hu X
    have hprojY : q.projection.map (algebraMap k A) *ᵥ
        cU.equiv A (a.differential u X - X) = 0 := by
      rw [← hY, ← Lie.FiniteCoordinates.targetMatrix_mulVec, Matrix.mulVec_mulVec, hpCA,
        Matrix.zero_mulVec]
    rw [map_sub (cU.equiv A), Matrix.mulVec_sub, sub_eq_zero] at hprojY
    rw [Matrix.mulVec_mulVec, ← q.intertwines A u, ← Matrix.mulVec_mulVec,
      ← MatrixRepresentation.affineAction_apply, AutomorphicAction.finiteRepresentation_affineAction]
    exact hprojY
  have hsurj (v : Fin q.dimension → A) :
      q.projection.map (algebraMap k A) *ᵥ (q.sectionMap.map (algebraMap k A) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, q.right_inverse,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨X, hX⟩ := (cU.equiv A).surjective (q.sectionMap.map (algebraMap k A) *ᵥ v)
  have hv := hsurj v
  rw [← hX] at hv
  rw [← hv]
  exact (hvec X).trans (Matrix.one_mulVec _).symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "𝒢ₛ" => fun r => IntegralModel.specialFibre (𝒢 r)
local notation "a" => P.moyPrasadSpecialFibreAction hG hP h x
local notation "c" => P.moyPrasadSpecialFibreLieCoordinates hG hP h x
local notation "ι" => fun hrs => IntegralModel.Hom.specialFibreMap (P.moyPrasadModelHom hG hP h x hrs)
local notation "q" => P.moyPrasadSpecialFibreGradedQuotient hG hP h x

set_option quotPrecheck false in
local notation "k" => 𝓀[F]
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k

private local instance (r : ℝ≥0) : IsAffine (𝒢 r).specialFibre.X.left :=
  isAffine_of_isAffineHom (𝒢 r).specialFibre.X.hom

/-- The commutator with a depth-`t` point differentiates to the difference between
conjugation and the identity, in the image of the tangent map from depth `t + r`. -/
theorem moyPrasadSpecialFibre_differential_sub (t r : ℝ≥0)
    (A : CommAlgCat.{u} (CommRingCat.of k)) (g : (𝒢ₛ t).affinePoints A)
    (X : Additive (lieKernel (𝒢ₛ r) A)) :
    ∃ Y : Additive (lieKernel (𝒢ₛ (t + r)) A),
      Lie.targetMapLinear (ι (show r ≤ t + r from le_add_self)) A Y =
        (a r).differential (g ≫ (ι (show (0 : ℝ≥0) ≤ t from zero_le)).hom.hom) X - X :=
  targetMap_eq_differential_sub_of_commutator (IntegralModel.residueBaseMap ↥𝒪[F])
    (P.moyPrasadModelHom hG hP h x (show (0 : ℝ≥0) ≤ t from zero_le)).hom
    (P.moyPrasadModelHom hG hP h x (show r ≤ t + r from le_add_self)).hom
    (P.moyPrasadModelAction hG hP h x r) (P.moyPrasadModelCommutator hG hP h x t r)
    (P.moyPrasadModelCommutator_comp hG hP h x t r _ _)
    (P.moyPrasadModelCommutator_one_right hG hP h x t r) A g X

/-- The tangent image of a strictly deeper model lies in the strict-depth subspace. -/
theorem moyPrasadSpecialFibre_range_le_deeperLie {r s : ℝ≥0} (hrs : r < s) :
    LinearMap.range ((c s).targetMatrix (c r) (ι hrs.le) k₀).mulVecLin ≤
      P.moyPrasadSpecialFibreDeeperLie hG hP h x r :=
  le_iSup_of_le (f := fun s : {s : ℝ≥0 // r < s} =>
    LinearMap.range ((c s.val).targetMatrix (c r) (ι s.property.le) k₀).mulVecLin) ⟨s, hrs⟩ le_rfl

/-- Every point coming from a strictly positive-depth special fibre acts trivially
on the quotient Lie representation, over every affine residue-field algebra. -/
theorem moyPrasadSpecialFibreGradedQuotient_affineMatrix_eq_one {t : ℝ≥0} (ht : 0 < t)
    (r : ℝ≥0) (A : CommAlgCat.{u} (CommRingCat.of k)) (g : (𝒢ₛ t).affinePoints A) :
    (q r).representation.affineMatrix A
      (g ≫ (ι (show (0 : ℝ≥0) ≤ t from zero_le)).hom.hom) = 1 :=
  quotient_affineMatrix_eq_one (a r) (c r) (c (t + r)) (ι (show r ≤ t + r from le_add_self))
    rfl (P.moyPrasadSpecialFibre_range_le_deeperLie hG hP h x (lt_add_of_pos_left r ht))
    (q r) A _ (fun X => P.moyPrasadSpecialFibre_differential_sub hG hP h x t r A g X)

end Langlands.Geometry.Building.ParahoricBuildingData
