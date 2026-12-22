import Langlands.Endoscopy.EllipticSL2.UpperNormalizer
import Langlands.Endoscopy.EllipticSL2.OrientedSplitting
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Conjugating the pinned torus to the elliptic torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 160000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "Y" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "bc" => algebraBaseMap F K

section Geometry

/-- A maximal torus contained on geometric points in a closed torus
identifies with that torus over the ambient group. -/
theorem torusIso_of_containment [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {T Z : CommGroupScheme (Spec (CommRingCat.of K))}
    {i : T.toGrp ⟶ G} {j : Z.toGrp ⟶ G}
    (hi : IsMaximalTorus i) (hj : IsMaximalTorus j)
    (h : ∀ z : Y ⟶ Z.toGrp.X, ∃ x : Y ⟶ T.toGrp.X, x ≫ i.hom.hom = z ≫ j.hom.hom) :
    ∃ e : T ≅ Z, CommGroupScheme.groupHom e.hom ≫ j = i := by
  have : Smooth Z.toGrp.X.hom := hj.1.smooth
  have : IsReduced Z.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ Z.toGrp.X.hom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (i := j) hi.2.1 (by
    intro y hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    exact SubgroupFunctor.mem_range.mpr (h z))
  have : IsIso f := hj.2.2 T i f hi.1 hi.2.1 hf
  let e : T ≅ Z :=
    { hom := Additive.ofMul (asIso f).inv
      inv := Additive.ofMul (asIso f).hom
      hom_inv_id := congrArg Additive.ofMul (asIso f).inv_hom_id
      inv_hom_id := congrArg Additive.ofMul (asIso f).hom_inv_id }
  refine ⟨e, ?_⟩
  change (asIso f).inv ≫ j = i
  rw [Iso.inv_comp_eq]
  exact hf.symm

set_option maxHeartbeats 30000 in
private theorem basePoints_apply {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : Y ⟶ ((GroupScheme.baseChange bc).obj G).X) :
    basePoints F K G x = Lie.affineBaseChangeEquiv F K G K
      ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫ x) := by
  unfold basePoints
  rw [MulEquiv.trans_apply]
  apply congrArg (Lie.affineBaseChangeEquiv F K G K)
  rfl

set_option maxHeartbeats 30000 in
theorem basePoints_target {H G : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X) :
    basePoints F K G (x ≫ ((GroupScheme.baseChange bc).map i).hom.hom) =
      affinePointsTarget H i R (basePoints F K H x) := by
  rw [basePoints_apply, affinePointsTarget_apply, basePoints_apply, ← Category.assoc]
  exact Lie.affineBaseChangeEquiv_target F K i («A» := K) _

variable [IsAlgClosed K] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {Z : CommGroupScheme (Spec (CommRingCat.of F))} (i : Z.toGrp ⟶ G)
  (pin : GaloisPinningData F K G) (h : affinePoints G (CommAlgCat.of F K))

/-- Checking containment in the conjugated pinned torus on geometric points
constructs the isomorphism used by the splitting invariant. -/
theorem exists_conjugatingIso_of_points (hi : IsMaximalTorus i)
    (hc : ∀ z : affinePoints Z.toGrp R, ∃ x : Y ⟶ pin.toSplitPinning.torus.toGrp.X,
      h * basePoints F K G (x ≫ pin.toSplitPinning.inclusion.hom.hom) * h⁻¹ =
        affinePointsTarget Z.toGrp i R z) :
    ∃ e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange bc).obj Z,
      IsConjugatingIso pin i h e := by
  let B := GroupScheme.baseChange bc
  let g := (basePoints F K G).symm h
  let j := pin.toSplitPinning.inclusion ≫ ((B.obj G).innerIso g).hom
  have he (x : Y ⟶ pin.toSplitPinning.torus.toGrp.X) :
      basePoints F K G (x ≫ j.hom.hom) =
        h * basePoints F K G (x ≫ pin.toSplitPinning.inclusion.hom.hom) * h⁻¹ := by
    unfold j
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      constantPoint_self, map_mul, map_mul, map_inv]
    simp only [g, MulEquiv.apply_symm_apply]
  have hj := pin.toSplitPinning.isMaximalTorus.comp_iso ((B.obj G).innerIso g)
  have hK := (maximalTorusBaseChange F K G Z i hi.1 hi.2.1).mp hi
  obtain ⟨e, heq⟩ := torusIso_of_containment (i := j) hj hK (fun z => by
    obtain ⟨x, hx⟩ := hc (basePoints F K Z.toGrp z)
    refine ⟨x, (basePoints F K G).injective ?_⟩
    rw [he, hx, basePoints_target])
  refine ⟨e, fun x => ?_⟩
  rw [heq]
  exact he x

end Geometry

variable [CharZero F] {d : F} [Fact (¬ IsSquare d)]

local notation "ch" => ellipticChoice F d
local notation "T" => AlgebraicFundamentalGroup.Choice.scTorus (ch)
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)

attribute [local instance] coverAffine coverSmooth

omit [CharZero F] in
private theorem points_surjective {H G : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) [IsIso i] : Function.Surjective (affinePointsTarget H i R) := by
  intro x
  refine ⟨affinePointsTarget G (inv i) R x, ?_⟩
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
    IsIso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

theorem coverMatrix_surjective : Function.Surjective (coverMatrix d K) := by
  have := isIso_derivedProjection F (ch) (SpecialLinear.isSimplyConnected (Fin 2) F)
  exact (SpecialLinear.affinePointsEquiv (Fin 2) A R).surjective.comp
    (points_surjective ((ch).covering ≫ (ch).derivedInclusion))

variable [CharZero K] [IsSepClosure F K] (τ : Extension d →ₐ[F] K)

local notation "g" => eigenbasis (τ ω) (eval_omega_ne_zero τ)

/-- The geometric point of the derived cover with the ordered eigenbasis matrix. -/
def eigenbasisPoint : affinePoints (C) R :=
  (coverMatrix_surjective (d := d) (g)).choose

omit [IsSepClosure F K] in
theorem eigenbasisPoint_matrix : coverMatrix d K (eigenbasisPoint τ) = g :=
  (coverMatrix_surjective (d := d) (g)).choose_spec

theorem diagonalizes_scTorus (z : affinePoints (T).toGrp R) :
    ∃ v : Kˣ, (g)⁻¹ * coverMatrix d K (scTorusPoints F K (ch) z) * g =
      diag2 (v : K) v.ne_zero := by
  let x := affinePointsTarget (T).toGrp (CommGroupScheme.groupHom (ch).scToTorus) R z
  refine ⟨geometricEigenvalue τ x, ?_⟩
  rw [coverMatrix, MonoidHom.comp_apply, ← scTorusPoints_square]
  exact eigenbasis_diagonalizes_geometric τ x

variable {t : Fˣ} {pin : GaloisPinningData F K (ellipticChoice F d).cover}
  {a : pin.toSplitPinning.base.support}

/-- The diagonal coroot ensures that the eigenbasis identifies the pinned torus
with the full inverse image of the elliptic torus. -/
theorem exists_eigenbasisIso
    (hd : ∀ v : Kˣ, coverMatrix d K (basePoints F K (C)
      (pinnedCorootPoint pin a.val v ≫ pin.toSplitPinning.inclusion.hom.hom)) =
        diag2 (v : K) v.ne_zero) :
    ∃ e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange bc).obj (T),
      IsConjugatingIso pin (ch).scInclusion (eigenbasisPoint τ) e := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  apply exists_conjugatingIso_of_points _ _ _ (ch).scInclusion_isMaximalTorus
  intro z
  obtain ⟨v, hv⟩ := diagonalizes_scTorus τ z
  refine ⟨pinnedCorootPoint pin a.val v, coverMatrix_injective ?_⟩
  rw [map_mul, map_mul, map_inv, eigenbasisPoint_matrix, hd, ← hv]
  change (g) * ((g)⁻¹ * coverMatrix d K (scTorusPoints F K (ch) z) * g) * (g)⁻¹ =
    coverMatrix d K (scTorusPoints F K (ch) z)
  group

/-- Produce the geometric presentation for all regular lifts from rationality
of the pinning and the three matrix coordinates. -/
def UpperRootCoordinates.toPresentation
    (r : UpperRootCoordinates pin (coverMatrix d K) t a) (hr : IsRationalSplitting pin) :
    UpperRootPresentation τ t where
  pin := pin
  rational := hr
  h := eigenbasisPoint τ
  e := (exists_eigenbasisIso τ (a := a) r.diagonal).choose
  a := a
  conjugating := (exists_eigenbasisIso τ (a := a) r.diagonal).choose_spec
  basis := eigenbasisPoint_matrix τ
  maps := r.hasUpperRootMaps coverMatrix_injective

end Langlands.Endoscopy.EllipticSL2
