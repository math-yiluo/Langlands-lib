import Langlands.Stabilization.Descent.UnitaryChart
import Langlands.Stabilization.Descent.UnitaryScalarDescent
import Langlands.Stabilization.Descent.UnitaryFrameProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExampleProof
import Langlands.Stabilization.TwistedElliptic.GeometricSpecial
import Langlands.GroupScheme.Reductive.PinningGroupIsoTransport
import Langlands.GroupScheme.SpecialLinearWeilPointModels
import Langlands.GroupScheme.Rational.RootPointLieGalois
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.CorepresentedSmooth
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof

/-! # The rational unitary identity in the alternating pinning -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Matrix hiding J
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy Endoscopy.SimultaneousTransfer
open TwistedElliptic TwistedElliptic.Centralizer TwistedElliptic.InnerFormCochain
open TwistedElliptic.SpecialPrenormRealization (model model_reductive coord coord_det coord_injective
  coord_surjective map_composite exists_duality)
open TwistedElliptic.PairExpansionUnitaryExample
open private P J R det_P_ne det_R J_mul_neg R_mul_J intertwine Acts split_form
  quasiSemisimple_duality rational_duality descend_twist quasiSplit_alternating
  pointChart pointChart_iso pointChart_smul dual_unique dual_reverse dual_map map_det_one
  full_one trivial_positive from
  Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExampleProof

namespace AlternatingChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℚ
local notation "C" => CommRingCat.of K
local notation "V" => model K
local notation "Mat" => Matrix (Fin 4) (Fin 4) K
local notation "Ga" => VectorGroup.groupScheme C 1
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure ℚ)
local notation "pt" => Over.mk (𝟙 (Spec C))

variable {G H : GroupScheme (Spec (CommRingCat.of ℚ))}

local instance affineG : IsAffineHom (Ga).X.hom := VectorGroup.isAffineHom_groupScheme C 1
local instance affineV : IsAffineHom (V).X.hom := (model_reductive K).isAffineHom
local instance affineClosure [IsAffineHom H.X.hom] : IsAffineHom (overClosure H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (toAlgebraicClosure ℚ))
  infer_instance

open SpecialLinear.FinSucc

private def line (i : Fin 3) : Ga ⟶ V :=
  SpecialLinear.Root.rootMap C (show i.castSucc ≠ i.succ by fin_cases i <;> decide)

private def vector (i : Fin 3) : Additive (lieKernel V K) :=
  Lie.targetMapLinear (line i) K (VectorGroup.standardEpsilon K)

/-- In splitting coordinates the three simple root maps are elementary transvections. -/
private theorem line_matrix (i : Fin 3) (x : rationalPoints Ga) :
    coord (rationalPoints.map (line i) x) = Matrix.transvection i.castSucc i.succ
      ((Scheme.ΓSpecIso C).hom ((VectorGroup.coordinates C 1 pt x).toAdd 0)) := by
  exact congrArg Subtype.val (SpecialLinear.Root.rationalMatrixEquiv_rootMap K
    (show i.castSucc ≠ i.succ by fin_cases i <;> decide) x)

private theorem affine_parameter (A : CommAlgCat C) (x : (algSpec C).obj (Opposite.op A) ⟶ (Ga).X) :
    (Corepresented.affinePointsEquiv (VectorGroup.functor C 1)
      (VectorGroup.corepresentableBy C 1) A x).toAdd 0 = (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((VectorGroup.coordinates C 1 ((algSpec C).obj (Opposite.op A)) x).toAdd 0) := by
  have h := congrArg (fun z : Multiplicative (Fin 1 → A) => z.toAdd 0)
    (Corepresented.map_affineSectionsIso_pointsEquiv
      (VectorGroup.functor C 1) (VectorGroup.corepresentableBy C 1) A x)
  change (Corepresented.affineSectionsIso A).hom.hom.toRingHom
    ((VectorGroup.coordinates C 1 ((algSpec C).obj (Opposite.op A)) x).toAdd 0) = _ at h
  rw [Corepresented.affineSectionsIso_hom_ringHom] at h
  exact h.symm

private theorem vector_matrix (i : Fin 3) : lieMatrix (vector i) = single i.castSucc i.succ 1 := by
  have h := affinePointsEquiv_lieKernel (vector i)
  unfold vector line at h
  rw [lieKernelHomLinear_val, SpecialLinear.Root.affinePointsEquiv_rootMap,
    Matrix.SpecialLinearGroup.transvection_coe, add_right_inj] at h
  have he : (Corepresented.affinePointsEquiv (VectorGroup.functor C 1)
      (VectorGroup.corepresentableBy C 1) (CommAlgCat.of K (DualNumber K))
      (VectorGroup.standardEpsilon K).toMul.val).toAdd 0 = TrivSqZeroExt.inr (1 : K) := by
    rw [affine_parameter]
    exact congrFun (RelativeRoot.vectorAffineCoordinates_vectorLiePoint
      (VectorGroup.coordinates C 1) VectorGroup.isNaturalVectorCoordinates (fun _ => (1 : K))) 0
  rw [he] at h
  ext x y
  have hm := congrArg (fun A : Matrix (Fin 4) (Fin 4) (DualNumber K) => (A x y).snd) h.symm
  simpa [GeneralLinear.DualNumber.epsilonMatrix, Matrix.single_apply, apply_ite, vector, line] using hm

private theorem vector_mem (i : Fin 3) : vector i ∈ weightSpace (diagonalTorus 3 C)
    (rootChar 3 K i.castSucc i.succ) := by
  rw [mem_weightSpace_diagonalTorus_iff_support, vector_matrix, characterCoordEquiv_rootChar]
  intro x y hxy
  obtain ⟨rfl, rfl⟩ : x = i.castSucc ∧ y = i.succ := by
    by_contra h
    exact hxy (Matrix.single_apply_of_ne _ _ _ _ _ fun e => h ⟨e.1.symm, e.2.symm⟩)
  rfl

private theorem vector_ne (i : Fin 3) : vector i ≠ 0 := by
  intro h
  have h1 := congrArg (fun Y => lieMatrix Y i.castSucc i.succ) h
  change lieMatrix (vector i) i.castSucc i.succ = lieMatrix (0 : Additive (lieKernel V K)) i.castSucc i.succ at h1
  rw [vector_matrix, map_zero, Matrix.single_apply_same, Matrix.zero_apply] at h1
  exact one_ne_zero h1

open private lineCoordinate from Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof

private theorem repin {k : Type} [Field k] {A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom A.X.hom] (p : SplitPinning A) (e : p.base.support ≃ Fin 3)
    (v : Fin 3 → Additive (lieKernel A (CommRingCat.of k)))
    (hv : ∀ a : p.base.support, v (e a) ∈ weightSpace p.inclusion (p.rootDatum.root a))
    (hn : ∀ i, v i ≠ 0) :
    ∃ (q : SplitPinning A) (u : q.base.support ≃ Fin 3),
      SubgroupFunctor.range q.inclusion = SubgroupFunctor.range p.inclusion ∧
        ∀ a : q.base.support, q.pinning.rootVector a = v (u a) := by
  let r : RootPinning p.inclusion p.rootDatum p.base := {
    trivialization := fun a => lineCoordinate (p.pinning.trivialization a) ⟨v (e a), hv a⟩
      (fun h => hn _ (congrArg Subtype.val h)) }
  refine ⟨{ p with pinning := r }, e, rfl, ?_⟩
  intro a
  change (1 : k) • v (e a) = v (e a)
  exact one_smul k _

private theorem pinning : ∃ (p : SplitPinning V) (e : p.base.support ≃ Fin 3),
    SubgroupFunctor.range p.inclusion = SubgroupFunctor.range (diagonalTorus 3 C) ∧
    ∀ a : p.base.support, p.pinning.rootVector a = vector (e a) := by
  obtain ⟨I₀, hI₀, A, hA, hred, B, e, -, he, -⟩ := exists_coordinateRootDatum 3 K
  let t := diagonalTorus 3 C
  have ht := isSplitTorus_diagonalTorus 3 K
  have hm := isMaximalTorus_diagonalTorus 3 K
  let p := RootPinning.ofSplitMaximalTorus (model_reductive K) ht t hm A hA B
  have hv (a : B.support) : vector (e a) ∈ weightSpace t (A.root a) := by
    rw [he a]
    exact vector_mem _
  let p₀ : SplitPinning V := ⟨model_reductive K, _, t, ht, hm, I₀, A, hA, hred, B, p⟩
  exact repin p₀ e vector hv vector_ne

open PinnedTwist

private theorem map_J (τ : Gal ℚ) : J.map τ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

private theorem transpose_J : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

private theorem det_J_ne : J.det ≠ 0 := by
  have h := congrArg Matrix.det J_mul_neg
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul (show J.det * (-J).det ≠ 0 by rw [h]; exact one_ne_zero)

private theorem rational_J (ε : Gal ℚ → Prop) (hG : IsConnectedReductive G)
    (e : overClosure G ≅ V) (he : Acts ε J e)
    (φ : V ≅ V) (hφ : ∀ x, coord (rationalPoints.map φ.hom x) * J * (coord x)ᵀ = J) :
    ∃ θ : G ≅ G, (bc).mapIso θ ≪≫ e = e ≪≫ φ := by
  let d := (e ≪≫ φ) ≪≫ e.symm
  have hd (x : rationalPoints (overClosure G)) :
      rationalPoints.map e.hom (rationalPoints.mapEquiv d x) =
        rationalPoints.map φ.hom (rationalPoints.map e.hom x) := by
    change rationalPoints.map e.hom (rationalPoints.map d.hom x) = _
    rw [← map_composite, show d ≪≫ e = e ≪≫ φ by simp [d], map_composite]
  obtain ⟨θ, hθ⟩ := descend_twist hG d (by
    intro τ x
    have hs := map_J τ
    apply (rationalPoints.mapEquiv e).injective
    apply coord_injective
    change coord (rationalPoints.map e.hom _) = coord (rationalPoints.map e.hom _)
    rw [hd]
    refine dual_unique det_J_ne (coord_det _) ?_ (hφ _)
    by_cases h : ε τ
    · have hc (y : rationalPoints (overClosure G)) :
          coord (rationalPoints.map e.hom (rationalConjugate ℚ K G τ y)) =
            (coord (rationalPoints.map φ.hom (rationalPoints.map e.hom y))).map τ :=
        dual_unique det_J_ne (map_det_one τ _) ((he τ y).2 h) (dual_map τ hs (hφ _))
      rw [hc, hd, hc]
      exact dual_map τ hs (hφ _)
    · rw [(he τ _).1 h, hd, (he τ _).1 h]
      exact dual_map τ hs (hφ _))
  exact ⟨θ, by rw [← hθ]; simp [d]⟩

private def tr (i : Fin 3) (t : K) : Mat := Matrix.transvection i.castSucc i.succ t

private theorem tr_map (i : Fin 3) (t : K) (τ : Gal ℚ) :
    (tr i t).map τ = tr i (τ t) := by
  exact congrArg Subtype.val (SpecialLinear.Root.map_transvection τ.toRingHom
    (show i.castSucc ≠ i.succ by fin_cases i <;> decide) t)

set_option maxHeartbeats 3000000 in
private theorem tr_dual (i : Fin 3) (t : K) : tr i.rev t * J * (tr i t)ᵀ = J := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [tr, Matrix.transvection, J, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.single_apply, Matrix.one_apply, Fin.rev]

private def parameter (x : rationalPoints Ga) : K :=
  (Scheme.ΓSpecIso C).hom ((VectorGroup.coordinates C 1 pt x).toAdd 0)

private def conjugate (σ : Gal ℚ) (x : rationalPoints Ga) : rationalPoints Ga :=
  let b := galoisBaseMap ℚ K σ
  rationalPoints.map (VectorGroup.baseEndomorphismIso b 1).hom (baseChangeSectionHom b Ga x)

private theorem parameter_conjugate (σ : Gal ℚ) (x : rationalPoints Ga) :
    parameter (conjugate σ x) = σ (parameter x) := by
  let a := galoisBaseMap ℚ K σ
  let y := baseChangeSectionHom a Ga x
  have hy : (baseChangePointsEquiv a Ga pt y).left = a ≫ x.left := by
    rw [baseChangePointsEquiv_left, baseChangeSectionHom_fst]
  change (Scheme.ΓSpecIso C).hom ((VectorGroup.coordinates C 1 pt
    (y ≫ (VectorGroup.baseEndomorphismIso a 1).hom.hom.hom)).toAdd 0) = _
  rw [VectorGroup.coordinates_baseEndomorphismIso_hom,
    VectorGroup.baseEndomorphismCoordinates, MulEquiv.trans_apply]
  erw [VectorGroup.coordinates_apply ((Over.map a).obj pt) (baseChangePointsEquiv a Ga pt y) 0,
    hy, Scheme.Hom.comp_appTop]
  change ((a.appTop ≫ (Scheme.ΓSpecIso C).hom).hom) _ = _
  unfold a galoisBaseMap
  rw [Scheme.ΓSpecIso_naturality]
  unfold parameter
  erw [VectorGroup.coordinates_apply pt x 0]
  rfl

private theorem conjugate_surjective (σ : Gal ℚ) : Function.Surjective (conjugate σ) := by
  intro x
  refine ⟨conjugate σ.symm x, ?_⟩
  have h : parameter (conjugate σ (conjugate σ.symm x)) = parameter x := by
    rw [parameter_conjugate, parameter_conjugate, AlgEquiv.apply_symm_apply]
  apply VectorGroup.points_ext
  intro j
  fin_cases j
  exact (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv.injective h

private theorem ga_ext {A : GroupScheme (Spec C)} [IsAffineHom A.X.hom]
    {f g : Ga ⟶ A} (h : ∀ x, rationalPoints.map f x = rationalPoints.map g x) : f = g := by
  have : Smooth (Ga).X.hom := Corepresented.smooth_groupScheme_iff.mpr inferInstance
  have : IsReduced (Ga).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ (Ga).X.hom
  apply Grp.hom_ext
  exact hom_ext_rationalPoints h

private theorem map_comp {A B D : GroupScheme (Spec C)} (f : A ⟶ B) (g : B ⟶ D)
    (x : rationalPoints A) : rationalPoints.map (f ≫ g) x =
      rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem map_cancel {A B : GroupScheme (Spec C)} (f : A ≅ B) (x : rationalPoints B) :
    rationalPoints.map f.hom (rationalPoints.map f.inv x) = x :=
  (rationalPoints.mapEquiv f).apply_symm_apply x

private def curve (f : overClosure H ≅ V) (i : Fin 3) : Ga ⟶ overClosure H := line i ≫ f.inv

private theorem curve_coord (f : overClosure H ≅ V) (i : Fin 3) (x : rationalPoints Ga) :
    coord (rationalPoints.map f.hom (rationalPoints.map (curve f i) x)) = tr i (parameter x) := by
  rw [curve, map_comp, map_cancel]
  exact line_matrix _ _

private def Dual (f : overClosure H ≅ V) (d : overClosure H ≅ overClosure H) : Prop :=
  ∀ x, coord (rationalPoints.map f.hom (rationalPoints.map d.hom x)) * J *
    (coord (rationalPoints.map f.hom x))ᵀ = J

private theorem curve_dual [IsAffineHom H.X.hom] (f : overClosure H ≅ V)
    (d : overClosure H ≅ overClosure H) (hd : Dual f d) (i : Fin 3) :
    curve f i ≫ d.hom = curve f i.rev := by
  apply ga_ext
  intro x
  rw [map_comp]
  apply (rationalPoints.mapEquiv f).injective
  apply coord_injective
  change coord (rationalPoints.map f.hom _) = coord (rationalPoints.map f.hom _)
  refine dual_unique det_J_ne (coord_det _) (hd _) ?_
  rw [curve_coord, curve_coord]
  exact tr_dual _ _

open Classical in
private def index (ε : Gal ℚ → Prop) (σ : Gal ℚ) (i : Fin 3) := if ε σ then i.rev else i

private theorem curve_conjugate (f : overClosure H ≅ V) (ε : Gal ℚ → Prop) (hf : Acts ε J f)
    (σ : Gal ℚ) (i : Fin 3) (x : rationalPoints Ga) :
    rationalConjugate ℚ K H σ (rationalPoints.map (curve f i) x) =
      rationalPoints.map (curve f (index ε σ i)) (conjugate σ x) := by
  apply (rationalPoints.mapEquiv f).injective
  apply coord_injective
  change coord (rationalPoints.map f.hom _) = coord (rationalPoints.map f.hom _)
  rw [curve_coord, parameter_conjugate]
  by_cases h : ε σ
  · refine dual_unique det_J_ne (map_det_one σ _) ((hf σ _).2 h) ?_
    rw [curve_coord, tr_map, index, ite_eq_left h]
    exact tr_dual _ _
  · rw [(hf σ _).1 h, curve_coord, tr_map, index, ite_eq_right h]

private theorem curve_galois [IsAffineHom H.X.hom] (f : overClosure H ≅ V)
    (ε : Gal ℚ → Prop) (hf : Acts ε J f) (σ : Gal ℚ) (i : Fin 3) :
    Lie.baseChangeGaloisEquiv ℚ K H σ
      (Lie.targetMapLinear (curve f i) K (VectorGroup.standardEpsilon K)) =
    Lie.targetMapLinear (curve f (index ε σ i)) K (VectorGroup.standardEpsilon K) := by
  exact differential_of_point_transport σ (curve f i) (curve f (index ε σ i))
    (conjugate_surjective σ) (curve_conjugate f ε hf σ i)

open private UnitaryOrbit.FrameProof.Diag UnitaryOrbit.FrameProof.torus_mem from
  Langlands.Stabilization.Descent.UnitaryFrameProof

private theorem diag_conjugate (X : Mat) (h : ∀ i j, i ≠ j → X i j = 0) :
    ∀ i j, i ≠ j → (J * Xᵀ * -J) i j = 0 := by
  intro i j hij
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) |
    (simp [J]; apply h; decide)

private theorem diag_image (σ : Gal ℚ) (x y : rationalPoints V)
    (hy : coord y * J * ((coord x).map σ)ᵀ = J)
    (hx : ∀ i j, i ≠ j → coord x⁻¹ i j = 0) :
    ∀ i j, i ≠ j → coord y i j = 0 := by
  have hi : ((coord x).map σ)ᵀ * ((coord x⁻¹).map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have he : (coord x⁻¹).map σ * (coord x).map σ = 1 := by
      change σ.toRingHom.mapMatrix (coord x⁻¹) * σ.toRingHom.mapMatrix (coord x) = 1
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rw [he, transpose_one]
  have he := congrArg (fun W : Mat => W * ((coord x⁻¹).map σ)ᵀ * -J) hy
  rw [mul_assoc (coord y * J), hi, mul_one, mul_assoc (coord y), J_mul_neg, mul_one] at he
  rw [he]
  exact diag_conjugate _ fun i j hij => by rw [Matrix.map_apply, hx i j hij, map_zero]

section Pinning

variable [IsAffineHom H.X.hom] (f : overClosure H ≅ V) (q : SplitPinning (overClosure H))

private def StandardTorus : Prop := ∀ x : rationalPoints (overClosure H),
    x ∈ (SubgroupFunctor.range q.inclusion).carrier pt ↔ UnitaryOrbit.FrameProof.Diag (coord (rationalPoints.map f.hom x))

private theorem standard_pinning : ∃ (p : SplitPinning (overClosure H)) (e : p.base.support ≃ Fin 3),
    StandardTorus f p ∧ ∀ a : p.base.support, p.pinning.rootVector a =
      Lie.targetMapLinear (curve f (e a)) K (VectorGroup.standardEpsilon K) := by
  obtain ⟨p, e, ht, hv⟩ := pinning
  refine ⟨p.mapGroupIso f.symm, e, ?_, ?_⟩
  · intro x
    rw [← UnitaryOrbit.FrameProof.torus_mem, ← ht, SplitPinning.mapGroupIso_inclusion]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      change rationalPoints.map p.inclusion y = rationalPoints.map f.hom
        (rationalPoints.map (p.inclusion ≫ f.inv) y)
      rw [map_comp, map_cancel]
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change rationalPoints.map p.inclusion y = rationalPoints.map f.hom x at hy
      change rationalPoints.map (p.inclusion ≫ f.inv) y = x
      rw [map_comp, hy]
      exact (rationalPoints.mapEquiv f).symm_apply_apply _
  · intro a
    rw [SplitPinning.mapGroupIso_rootVector, hv, curve, Lie.targetMapLinear_comp]
    rfl

local instance torus_smooth (p : SplitPinning (overClosure H)) : Smooth p.torus.toGrp.X.hom :=
  p.isSplitTorus.smooth
local instance torus_reduced (p : SplitPinning (overClosure H)) : IsReduced p.torus.toGrp.X.left :=
  Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ p.torus.toGrp.X.hom

private theorem descend_torus (ht : StandardTorus f q) (ε : Gal ℚ → Prop) (hf : Acts ε J f) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of ℚ))) (j : T.toGrp ⟶ H)
      (e : q.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap ℚ K)).obj T),
      q.inclusion = CommGroupScheme.groupHom e.hom ≫ (bc).map j := by
  have h (σ : Gal ℚ) (x : rationalPoints (overClosure H))
      (hx : x ∈ (SubgroupFunctor.range q.inclusion).carrier pt) :
      rationalConjugate ℚ K H σ x ∈ (SubgroupFunctor.range q.inclusion).carrier pt := by
    rw [ht]
    by_cases he : ε σ
    · apply diag_image σ _ _ ((hf σ x).2 he)
      rw [← map_inv]
      exact (ht _).mp (Subgroup.inv_mem _ hx)
    · rw [(hf σ x).1 he]
      intro i j hij
      rw [Matrix.map_apply, (ht x).mp hx i j hij, map_zero]
  have hi : IsClosedSubgroup q.inclusion := q.isMaximalTorus.2.1
  obtain ⟨A, j, r, -, _, hr⟩ := GroupScheme.Descent.GaloisInvariantClosedSubgroup.exists_descent hi
    (GroupScheme.Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hi h)
  let : Flat (algebraBaseMap ℚ K) := (fieldExtension_fpqc ℚ K).2.1
  let : Surjective (algebraBaseMap ℚ K) := (fieldExtension_fpqc ℚ K).1
  let : QuasiCompact (algebraBaseMap ℚ K) := (fieldExtension_fpqc ℚ K).2.2
  let T : CommGroupScheme (Spec (CommRingCat.of ℚ)) :=
    { toGrp := A
      comm := isCommMonObj_of_baseChange (algebraBaseMap ℚ K) A
        (MultiplicativeTypeCharacterization.isCommMonObj_of_iso r) }
  refine ⟨T, j, CommGroupScheme.isoOfGroupIso r.symm, ?_⟩
  change q.inclusion = r.inv ≫ (GroupScheme.baseChange (algebraBaseMap ℚ K)).map j
  rw [hr, Iso.inv_hom_id_assoc]

private theorem dual_torus (ht : StandardTorus f q)
    (d : overClosure H ≅ overClosure H) (hd : Dual f d) :
    ∃ s : q.torus ≅ q.torus, q.inclusion ≫ d.hom = CommGroupScheme.groupHom s.hom ≫ q.inclusion := by
  have hinv : Dual f d.symm := by
    intro x
    have h := hd (rationalPoints.map d.inv x)
    rw [map_cancel] at h
    exact dual_reverse (.inr transpose_J) h
  have keep (v : overClosure H ≅ overClosure H) (hv : Dual f v) (x : rationalPoints (overClosure H))
      (hx : x ∈ (SubgroupFunctor.range q.inclusion).carrier pt) :
      rationalPoints.map v.hom x ∈ (SubgroupFunctor.range q.inclusion).carrier pt := by
    rw [ht]
    have hm (X : Mat) : X.map (1 : Gal ℚ) = X := by ext; rfl
    apply diag_image 1 (rationalPoints.map f.hom x) _ (by rw [hm]; exact hv x)
    rw [← map_inv]
    exact (ht _).mp (Subgroup.inv_mem _ hx)
  have hi : IsClosedSubgroup q.inclusion := q.isMaximalTorus.2.1
  have h : SubgroupFunctor.range (q.inclusion ≫ d.hom) = SubgroupFunctor.range q.inclusion := by
    apply le_antisymm
    · apply SubgroupFunctor.range_le_of_algClosed_points hi
      rintro _ ⟨y, rfl⟩
      change rationalPoints.map (q.inclusion ≫ d.hom) y ∈ _
      rw [map_comp]
      exact keep d hd _ ⟨y, rfl⟩
    · apply SubgroupFunctor.range_le_of_algClosed_points (hi.comp_iso d)
      intro x hx
      obtain ⟨y, hy⟩ := keep d.symm hinv x hx
      refine ⟨y, ?_⟩
      change rationalPoints.map q.inclusion y = rationalPoints.map d.inv x at hy
      change rationalPoints.map (q.inclusion ≫ d.hom) y = x
      rw [map_comp, hy, map_cancel]
  have h₁ : (SubgroupFunctor.range q.inclusion).IsRepresentedBy (q.inclusion ≫ d.hom) :=
    ⟨(hi.comp_iso d).mono_overHom, h⟩
  have h₂ := hi.isRepresentedBy_range
  exact ⟨CommGroupScheme.isoOfGroupIso (h₁.isoOfIsRepresentedBy h₂),
    (h₁.isoOfIsRepresentedBy_hom_comp h₂).symm⟩

private theorem unique_weight {k : Type} [Field k] {A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom A.X.hom] (hA : IsConnectedReductive A)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (ht : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ A)
    {χ χ' : characterLattice T} {x : Additive (lieKernel A (CommRingCat.of k))}
    (hx : x ≠ 0) (h : x ∈ weightSpace i χ) (h' : x ∈ weightSpace i χ') : χ = χ' := by
  let := hA.smooth
  by_contra hn
  exact hx ((Submodule.disjoint_def.mp (weightSpace_disjoint ht i hn)) _ h h')

private theorem vector_injective : Function.Injective q.pinning.rootVector := by
  intro a b hab
  apply Subtype.ext
  apply q.rootDatum.root.injective
  have ha := q.pinning.rootVector_mem a
  rw [hab] at ha
  exact unique_weight q.isConnectedReductive q.isSplitTorus q.inclusion
    (q.pinning.rootVector_ne_zero b) ha (q.pinning.rootVector_mem b)

private theorem vector_action (ε : Gal ℚ → Prop) (hf : Acts ε J f)
    (e : q.base.support ≃ Fin 3) (hv : ∀ a : q.base.support, q.pinning.rootVector a =
      Lie.targetMapLinear (curve f (e a)) K (VectorGroup.standardEpsilon K)) :
    ∃ ρ : Gal ℚ →* Equiv.Perm q.base.support, SplitPinning.RootVectorsGaloisCompatible ℚ K q ρ := by
  have hi (σ : Gal ℚ) : Function.Involutive (index ε σ) := by
    intro i
    unfold index
    split <;> simp
  let r (σ : Gal ℚ) : Equiv.Perm q.base.support := (e.trans (hi σ).toPerm).trans e.symm
  have hr (σ : Gal ℚ) (a : q.base.support) : Lie.baseChangeGaloisEquiv ℚ K H σ
      (q.pinning.rootVector a) = q.pinning.rootVector (r σ a) := by
    rw [hv, hv, curve_galois f ε hf]
    change _ = Lie.targetMapLinear (curve f (e (e.symm (index ε σ (e a))))) K _
    rw [e.apply_symm_apply]
  have h1 : r 1 = 1 := by
    ext a : 1
    apply vector_injective q
    rw [← hr, Lie.baseChangeGaloisEquiv_one]
    rfl
  have hm (σ τ : Gal ℚ) : r (σ * τ) = r σ * r τ := by
    ext a : 1
    apply vector_injective q
    rw [Equiv.Perm.mul_apply, ← hr, ← hr, ← hr, Lie.baseChangeGaloisEquiv_mul]
  exact ⟨⟨⟨r, h1⟩, hm⟩, hr⟩

open SplitPinning
open private weightSpace_eq_descended from Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof

private def torusIsoGroup {S : Scheme.{0}} {T T' : CommGroupScheme S}
    (e : T ≅ T') : T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

private theorem compatible [LocallyOfFiniteType H.X.hom] (ht : StandardTorus f q)
    (ε : Gal ℚ → Prop) (hf : Acts ε J f) (ρ : Gal ℚ →* Equiv.Perm q.base.support)
    (hv : SplitPinning.RootVectorsGaloisCompatible ℚ K q ρ) :
    ∃ D : GaloisCompatiblePinningData ℚ K H, D.pinning = q := by
  obtain ⟨T, j, e, he⟩ := descend_torus f q ht ε hf
  have hroot (σ : Gal ℚ) (a : q.base.support) :
      characterLattice.congr e (q.rootDatum.root (ρ σ a)) =
        characterLattice.galoisRepresentation ℚ K T σ (characterLattice.congr e (q.rootDatum.root a)) := by
    have ha := q.pinning.rootVector_mem a
    have hb := q.pinning.rootVector_mem (ρ σ a)
    rw [weightSpace_eq_descended ℚ K q j e he] at ha hb
    have hc := RelativeRoot.galois_mem_weightSpace ℚ K H j σ ha
    rw [hv σ a] at hc
    exact unique_weight q.isConnectedReductive (IsSplitTorus.of_iso (torusIsoGroup e.symm)
      q.isSplitTorus) ((bc).map j) (q.pinning.rootVector_ne_zero _) hb hc
  let x : q.NormalizedSimpleRootParametrizations := fun a =>
    Classical.choice (q.nonempty_normalizedRootParametrization a)
  exact ⟨⟨q, T, j, e, he, ρ, hroot, hv, x,
    rootMapsGaloisCompatible_of_rootVectors ℚ K q j e he ρ hroot hv x⟩, rfl⟩

private theorem groupHom_comp {X Y Z : CommGroupScheme (Spec C)} (v : X ⟶ Y) (w : Y ⟶ Z) :
    CommGroupScheme.groupHom (v ≫ w) = CommGroupScheme.groupHom v ≫
      CommGroupScheme.groupHom w := rfl

/-- Rigidity of the inner factor turns preservation of the torus and vectors into a pinned isomorphism. -/
private theorem pinned (ht : StandardTorus f q) (δ : overClosure H ≅ overClosure H)
    (hd : Dual f δ) (u : q.base.support ≃ Fin 3) (hv : ∀ a : q.base.support,
      q.pinning.rootVector a = Lie.targetMapLinear (curve f (u a)) K (VectorGroup.standardEpsilon K)) :
    ∃ i : q.Iso q, i.groupIso = δ := by
  obtain ⟨s, hs⟩ := dual_torus f q ht δ hd
  obtain ⟨e, n, hn⟩ := PinnedTwist.exists_pinned q δ
  have hn' : δ.hom = e.groupIso.hom ≫ ((overClosure H).innerIso n).hom := by rw [hn]; rfl
  rw [hn', ← Category.assoc, e.square, Category.assoc] at hs
  have ht' : IsNormalizingPoint q.inclusion n (e.torusIso.symm ≪≫ s) := by
    rw [IsNormalizingPoint, Iso.trans_hom, Iso.symm_hom, groupHom_comp,
      Category.assoc, ← hs, ← Category.assoc, ← groupHom_comp, e.torusIso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hv' (a : q.base.support) : ∃ b : q.base.support,
      Lie.targetMapLinear ((overClosure H).innerIso n).hom C (q.pinning.rootVector a) =
        q.pinning.rootVector b := by
    obtain ⟨c, hc⟩ := e.indexEquiv.surjective a
    let c' : q.base.support := ⟨c, (e.simple_iff c).mpr (hc.symm ▸ a.property)⟩
    have hc' : Lie.targetMapLinear e.groupIso.hom C (q.pinning.rootVector c') =
        q.pinning.rootVector a := by
      rw [e.rootVector_eq, show (⟨e.indexEquiv c', (e.simple_iff c').mp c'.property⟩ :
        q.base.support) = a from Subtype.ext hc]
    refine ⟨u.symm (u c').rev, ?_⟩
    rw [← hc', ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← hn', hv, hv,
      u.apply_symm_apply, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, curve_dual f δ hd]
  refine ⟨e, Iso.ext ?_⟩
  rw [hn', PinnedTwist.inner_trivial q n _ ht' hv', Category.comp_id]

private theorem pinned_J [LocallyOfFiniteType H.X.hom] (ε : Gal ℚ → Prop)
    (hf : Acts ε J f) (δ : overClosure H ≅ overClosure H) (hd : Dual f δ) :
    ∃ (D : GaloisCompatiblePinningData ℚ K H) (i : D.pinning.Iso D.pinning), i.groupIso = δ := by
  obtain ⟨p, e, ht, hv⟩ := standard_pinning f
  obtain ⟨ρ, hρ⟩ := vector_action f p ε hf e hv
  obtain ⟨D, rfl⟩ := compatible f p ht ε hf ρ hρ
  exact ⟨D, pinned f D.pinning ht δ hd e hv⟩

end Pinning

private theorem equiv_ext (hG : IsConnectedReductive (overClosure G))
    (hH : IsConnectedReductive H) (e e' : overClosure G ≅ overClosure H)
    (h : ∀ g, geomIso e g = geomIso e' g) : e = e' := by
  let := hG.smooth
  let := hH.isAffineHom
  let : IsReduced (overClosure G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ (overClosure G).X.hom
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  have hx := h (geomEquiv G x)
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at hx
  exact (geomEquiv H).injective hx

set_option maxHeartbeats 1600000 in
private theorem inner_chart (hG : IsConnectedReductive (overClosure G)) (hH : IsQuasiSplit H)
    (θ : G ≅ G) (e : overClosure G ≅ overClosure H) (ε : Gal ℚ → Prop) (hε : IsLocallyConstant ε)
    (f : overClosure H ≅ V) (hf : Acts ε J f) (a : K) (ha : a ^ 4 = -1)
    (ρ : Geom G →* Mat) (hinj : Function.Injective ρ)
    (hsur : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hm : ∀ t, ρ ((geomIso e).symm t) = coord (pointChart f t))
    (hdual : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P)
    (h0 : ∀ τ : Gal ℚ, ¬ ε τ → ∀ t, ρ (τ • t) = ρ ((geomIso e).symm (τ • geomIso e t)))
    (hP : ∀ τ : Gal ℚ, ε τ → ∀ t, ρ (τ • t) * P * ((ρ t).map τ)ᵀ = P)
    (hJ : ∀ τ : Gal ℚ, ε τ → ∀ t,
      ρ ((geomIso e).symm (τ • geomIso e t)) * J * ((ρ t).map τ)ᵀ = J) :
    ∃ (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L),
      (∀ t, ρ ((geomIso D.groupIso).symm (geomAut L.twist t)) * J *
        (ρ ((geomIso D.groupIso).symm t))ᵀ = J) ∧
      ρ ((geomIso D.groupIso).symm D.origin) = R a ∧
      ∀ τ, (¬ ε τ → D.u τ = 1) ∧ (ε τ → D.u τ = D.origin) := by
  classical
  have hR := hH.isConnectedReductive
  let : IsAffineHom H.X.hom := hR.isAffineHom
  let : Smooth H.X.hom := hR.smooth
  obtain ⟨φ, hφ⟩ := exists_duality J det_J_ne
  obtain ⟨ψ, hψ⟩ := rational_J ε hR f hf φ hφ
  have hd : Dual f ((bc).mapIso ψ) := by
    intro x
    rw [← map_composite, hψ, map_composite]
    exact hφ _
  have hpin := pinned_J f ε hf _ hd
  have hψ' (t : Geom H) : ρ ((geomIso e).symm (geomAut ψ t)) * J *
      (ρ ((geomIso e).symm t))ᵀ = J := by
    rw [hm, hm, geomAut, pointChart_iso, hψ]
    change coord (rationalPoints.map (f ≪≫ φ).hom _) * J * _ = J
    rw [map_composite]
    exact hφ _
  obtain ⟨r, hr⟩ := hsur _ (det_R a ha)
  let u : Gal ℚ → Geom H := fun τ => if ε τ then geomIso e r else 1
  have hu_cont : IsLocallyConstant u := hε.comp (fun b : Prop => if b then geomIso e r else 1)
  have hu (τ : Gal ℚ) (t : Geom G) :
      geomIso e (τ • t) = u τ * (τ • geomIso e t) * (u τ)⁻¹ := by
    by_cases h : ε τ
    · rw [show u τ = geomIso e r from ite_eq_left h]
      apply (geomIso e).symm.injective
      rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      let y := (geomIso e).symm (τ • geomIso e t)
      apply hinj
      rw [map_mul, map_mul, hr]
      exact intertwine a _ (ρ y) (ρ y⁻¹) (ρ r⁻¹) _
        (by rw [← map_mul, inv_mul_cancel, map_one])
        (by rw [← hr, ← map_mul, mul_inv_cancel, map_one]) (hP τ h t) (hJ τ h t)
    · rw [show u τ = 1 from ite_eq_right h, one_mul, inv_one, mul_one,
        hinj (h0 τ h t), MulEquiv.apply_symm_apply]
  have hc : (bc).mapIso θ ≪≫ e = e ≪≫ (bc).mapIso ψ ≪≫
      (overClosure H).innerIso ((geomEquiv H).symm (geomIso e r)) := by
    apply equiv_ext hG hR
    intro t
    simp only [InnerFormTransport.geomIso_trans, InnerFormTransport.geomIso_innerIso]
    apply (geomIso e).symm.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    let y := (geomIso e).symm (geomAut ψ (geomIso e t))
    apply hinj
    rw [map_mul, map_mul, hr]
    have hy := hψ' (geomIso e t)
    rw [MulEquiv.symm_apply_apply] at hy
    exact intertwine a _ (ρ y) (ρ y⁻¹) (ρ r⁻¹) _
      (by rw [← map_mul, inv_mul_cancel, map_one])
      (by rw [← hr, ← map_mul, mul_inv_cancel, map_one]) (hdual t) hy
  let origin := geomIso e r
  have hc' := geomIso_compatible e origin hc
  have hΘ : ∀ (σ : Gal ℚ) g, σ • geomAut θ g = geomAut θ (σ • g) :=
    InnerFormTransport.smul_geomAut θ
  have hP : ∀ (σ : Gal ℚ) b, σ • geomAut ψ b = geomAut ψ (σ • b) :=
    InnerFormTransport.smul_geomAut ψ
  have hzc := zeta_commute (geomIso e) (geomAut θ) (geomAut ψ) u origin hu hΘ hP hc'
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hz_cont : IsLocallyConstant (zeta (geomAut ψ) u origin) := by
    have h1 : IsLocallyConstant (fun σ : Gal ℚ => u σ * (σ • origin)) :=
      hu_cont.comp₂ (isLocallyConstant_smul origin) (· * ·)
    have h2 := hu_cont.comp (fun x => (geomAut ψ x)⁻¹)
    exact (h1.comp₂ h2 (· * ·)).comp₂ (IsLocallyConstant.const origin⁻¹) (· * ·)
  let L : QuasiSplitChart ℚ := ⟨H, hH, ψ, hpin⟩
  let D : TwistedInnerForm θ L := {
    groupIso := e
    origin := origin
    compatible := hc
    u := u
    z := zeta (geomAut ψ) u origin
    u_cont := hu_cont
    z_cont := hz_cont
    z_central := fun σ => isCentralPoint_of_commute hR (hzc σ)
    defect_central := fun σ τ => isCentralPoint_of_commute hR
      (defect_commute (geomIso e) u hu σ τ)
    defect_eq := fun σ τ =>
      zeta_defect (geomIso e) (geomAut θ) (geomAut ψ) u origin hu hΘ hP hc' σ τ
    group_descent := hu
    space_descent := fun σ p =>
      zeta_descent (geomIso e) (geomAut θ) (geomAut ψ) u origin hu hΘ hP hc' σ p }
  refine ⟨L, D, hψ', ?_, fun τ => ⟨fun h => ite_eq_right h, fun h => ite_eq_left h⟩⟩
  change ρ ((geomIso e).symm (geomIso e r)) = _
  rw [MulEquiv.symm_apply_apply, hr]

/-- An entry of the alternating form identifies the quadratic branch intrinsically. -/
private theorem branch {E : Type} [Field E] [Algebra ℚ E] (j : E →ₐ[ℚ] K)
    (B : Matrix (Fin 4) (Fin 4) E) (i a : K) (σ : Gal ℚ) (ε : Gal ℚ → Prop)
    (hB : B.map j = i • J) (hi : i ^ 2 = -1) (ha : a ^ 4 = -1) (hbar : σ a * a = 1)
    (h0 : ∀ τ : Gal ℚ, ¬ ε τ → ∀ x, τ (j x) = j x)
    (h1 : ∀ τ : Gal ℚ, ε τ → ∀ x, τ (j x) = σ (j x)) : ε = UnitaryOrbit.outer a := by
  have hmem : j (B 0 3) = i := by
    have h := congrArg (fun M : Mat => M 0 3) hB
    simpa [J] using h
  have hs : (a ^ 2) ^ 2 = i ^ 2 := by rw [← pow_mul, hi]; exact ha
  obtain ⟨x, hx⟩ : ∃ x, j x = a ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨_, hmem.trans h.symm⟩
    · exact ⟨-(B 0 3), by rw [map_neg, hmem, h]⟩
  have hn : σ (a ^ 2) ≠ a ^ 2 := by
    intro h
    have he : σ (a ^ 2) * a ^ 2 = 1 := by rw [map_pow, ← mul_pow, hbar, one_pow]
    rw [h, ← pow_two, hs, hi] at he
    norm_num at he
  funext τ
  apply propext
  constructor
  · intro h
    unfold UnitaryOrbit.outer
    rw [← hx, h1 τ h, hx]
    exact hn
  · intro h
    by_contra he
    apply h
    rw [← hx, h0 τ he]

private theorem form_eq : UnitaryOrbit.J = J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [UnitaryOrbit.J, UnitaryOrbit.d, UnitaryOrbit.S, Matrix.mul_apply, Fin.sum_univ_succ, J]

private theorem origin_eq (a : K) : UnitaryOrbit.R a = R a := by
  rw [UnitaryOrbit.R, form_eq]
  change (a • P) * J⁻¹ = R a
  rw [← R_mul_J, mul_assoc, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr det_J_ne), mul_one]

set_option maxHeartbeats 2000000 in
private theorem construct : UnitaryChartStatement := by
  unfold UnitaryChartStatement
  obtain ⟨E, hE, hA, hQ, hS, j, B, B', i, σ, a, ε, hB, hB', hi, hσ, ha, hbar, hε, hs, hact⟩ :=
    pairExpansionUnitaryArithmetic
  have hbranch := branch j (B'.gram⁻¹ : GeneralLinearGroup (Fin 4) E) i a σ ε hB' hi ha hbar
    (fun τ => (hact τ).1) (fun τ h x => ((hact τ).2 h x).trans ((hact σ).2 hs x).symm)
  have hne : i ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨G, hG, e, he⟩ := split_form E j B ε hact P 1 one_ne_zero (by rw [one_smul]; exact hB)
  obtain ⟨H, hH, f, hf⟩ := split_form E j B' ε hact J i hne hB'
  obtain ⟨φ, hφ⟩ := exists_duality P det_P_ne
  obtain ⟨θ, ht⟩ := rational_duality ε hG e he φ hφ
  have hθ := quasiSemisimple_duality θ (model_reductive (AlgebraicClosure ℚ)) e φ ht (by
    intro x
    apply coord_injective
    exact dual_unique det_P_ne (coord_det _) (hφ _) (dual_reverse (Or.inl (by simp [P])) (hφ x)))
  have hsplit := quasiSplit_alternating ε hH f hf
  let ρ : Geom G →* Mat := coord.comp (pointChart e).toMonoidHom
  have hinj : Function.Injective ρ := coord_injective.comp (pointChart e).injective
  have hsur (X : Mat) (hX : X.det = 1) : ∃ t, ρ t = X := by
    obtain ⟨x, hx⟩ := coord_surjective X hX
    obtain ⟨t, rfl⟩ := (pointChart e).surjective x
    exact ⟨t, hx⟩
  let d := e ≪≫ f.symm
  have hd (t : Geom G) : pointChart f (geomIso d t) = pointChart e t := by
    rw [pointChart_iso, show d ≪≫ f = e by simp [d]]
  have hP (τ : Gal ℚ) (h : ε τ) (t : Geom G) : ρ (τ • t) * P * ((ρ t).map τ)ᵀ = P := by
    change coord (pointChart e (τ • t)) * P * _ = _
    rw [pointChart_smul]
    exact (he τ _).2 h
  have hdual : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P := by
    intro t
    change coord (pointChart e (geomIso _ t)) * P * _ = _
    rw [pointChart_iso, ht]
    have hc : pointChart (e ≪≫ φ) t = rationalPoints.map φ.hom (pointChart e t) :=
      map_composite e φ _
    rw [hc]
    exact hφ _
  have hm (t : Geom H) : ρ ((geomIso d).symm t) = coord (pointChart f t) := by
    change coord (pointChart e _) = _
    rw [← hd, MulEquiv.apply_symm_apply]
  obtain ⟨L, D, hpin, horigin, hu⟩ := inner_chart ((model_reductive K).of_iso e)
      hsplit θ d ε hε f hf a ha ρ hinj hsur hm hdual (by
    intro τ h t
    change coord (pointChart e (τ • t)) = coord (pointChart e _)
    rw [← hd ((geomIso d).symm _), MulEquiv.apply_symm_apply, pointChart_smul, pointChart_smul]
    refine ((he τ _).1 h).trans (Eq.trans ?_ ((hf τ _).1 h).symm)
    change (coord (pointChart e t)).map τ = (coord (pointChart f (geomIso d t))).map τ
    rw [hd]) hP (by
    intro τ h t
    change coord (pointChart e ((geomIso d).symm (τ • geomIso d t))) * J *
      ((coord (pointChart e t)).map τ)ᵀ = _
    rw [← hd, MulEquiv.apply_symm_apply, ← hd t, pointChart_smul]
    exact (hf τ _).2 h)
  have hfix := full_one hG θ ρ hinj hdual
  have hcomm := SpecialPrenormObstruction.unitary_commutant hG θ 1 ρ a ha hinj
    (fun _ => coord_det _) hsur hfix
  have hD : ρ ((geomIso D.groupIso).symm (D.u σ)) = R a := by
    rw [(hu σ).2 hs, horigin]
  have hno := SpecialPrenormObstruction.unitary_geometric_obstruction hG 1 D σ hσ ρ
    σ.toRingEquiv.toRingHom a ha hbar hinj (fun _ => coord_det _) hsur (hP σ hs) hD hfix
  refine ⟨⟨G, hG, θ, L, D, e, ρ, hθ, PairExpansion.splitRegular_of_commutant hG θ 1 hcomm,
    PairExpansion.elliptic_of_commutant hG θ 1 hθ hcomm, trivial_positive hG θ hcomm, ?_,
    fun _ => rfl, hinj, fun _ => coord_det _, hsur, hdual, hfix, a, ha,
    ⟨σ, hσ, hbranch ▸ hs, hbar⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq x hx
    exact hno ⟨x, hx.symm ▸ hq⟩
  · intro τ t
    rw [← hbranch]
    refine ⟨fun h => ?_, fun h => hP τ h t⟩
    change coord (pointChart e (τ • t)) = _
    rw [pointChart_smul]
    exact (he τ _).1 h
  · dsimp only
    intro t
    rw [form_eq]
    exact hpin t
  · rw [origin_eq]
    exact horigin
  · rw [← hbranch]
    exact hu

end AlternatingChart

/-- The rational unitary identity with its alternating pinning and specified origin. -/
theorem unitaryChart : UnitaryChartStatement := AlternatingChart.construct

end Langlands.Stabilization.Descent
