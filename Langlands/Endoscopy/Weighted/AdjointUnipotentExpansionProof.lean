import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Rational.TorusCoordinateWeights
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.HomogeneousBasis
import Langlands.Endoscopy.Weighted.AdjointUnipotentEvaluation
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates

/-! # First-order expansion on a dynamic unipotent subgroup -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

namespace Expansion

open Corepresented Dynamic.GradedCoordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000

variable {k : Type u} [Field k]

section Model

open MvPolynomial

variable {F : CommAlgCat.{u} (CommRingCat.of k) ⥤ GrpCat.{u}}
  {B : CommAlgCat.{u} (CommRingCat.of k)} (e : (F ⋙ forget GrpCat).CorepresentableBy B)
  {I : Type u} [Fintype I] [DecidableEq I] (σ : TorusAction F I)
  {a : I → ℤ} {r : ℕ}

/-- In degree `r` on the `r`-th subgroup, evaluation only sees the linear terms. -/
theorem exists_point [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]
    (ha : a ≠ 0) (hr : 0 < r) (Z : F.obj (dualTest k))
    (hZ : Z ∈ weightSubgroup e σ (cyclicTail a r) (dualTest k)) :
    ∃ u ∈ weightSubgroup e σ (cyclicTail a r) (baseTest k),
      ∀ f : B, IsHomogeneous e σ (r • a) f → coord e u f = (coord e Z f).snd := by
  obtain ⟨n, d, x, hd, hrd, hx, hbij⟩ := exists_aeval_bijective_cyclicTail e σ ha r
  let P := cyclicTail a r
  let c := weightCorep e σ P
  let τ := weightAction e σ P
  let z : (cutFunctor (isCutOutBy_weightIdeal e σ P)).obj (dualTest k) := ⟨Z, hZ⟩
  obtain ⟨v, hv⟩ := exists_coord_eq c (x := x) hbij (A := baseTest k)
    (fun i => (coord c z (x i)).snd)
  refine ⟨v.1, v.2, fun f hf => ?_⟩
  have hφ : Function.Injective (multiplesHom (I → ℤ) a) := nsmul_left_injective_of_ne_zero ha
  let _ := gradedAlgebra c τ hφ (comp_cyclicTail_mem_range e σ r)
  let 𝒜 : ℕ → Submodule k (B ⧸ weightIdeal e σ P) := fun i =>
    homogeneousSubmodule c τ (multiplesHom (I → ℤ) a i)
  have hx' : ∀ i, x i ∈ 𝒜 (d i) := fun i => (mem_homogeneousSubmodule _ _ _ _).2 (hx i)
  let g := Ideal.Quotient.mk (weightIdeal e σ P) f
  have hg : g ∈ 𝒜 r := by
    refine (mem_homogeneousSubmodule _ _ _ _).2 ?_
    have he : comp c τ (r • a) g = g := by
      rw [show comp c τ (r • a) g = Ideal.Quotient.mk _ (comp e σ (r • a) f) from
        comp_restrict (isCutOutBy_weightIdeal e σ P)
          (fun t _ h => act_mem_weightSubgroup e σ P t h) _ _, hf.comp_self]
    exact he ▸ isHomogeneous_comp c τ (r • a) g
  obtain ⟨p, hp⟩ := hbij.2 g
  have h1 := Langlands.Algebra.GradedFormallySmooth.decompose_aeval 𝒜 hx' p r
  rw [hp, DirectSum.decompose_of_mem_same 𝒜 hg] at h1
  change coord c v g = (coord c z g).snd
  rw [h1, comp_aeval_apply, comp_aeval_apply]
  have hq : (weightedHomogeneousComponent d r p).IsWeightedHomogeneous d r :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  rw [aeval_eq_sum_of_isWeightedHomogeneous hd hr hq (fun i hi => (not_lt_of_ge (hrd i) hi).elim),
    aeval_eq_sum_of_isWeightedHomogeneous hd hr hq (fun i hi => (not_lt_of_ge (hrd i) hi).elim),
    TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv]
  simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl']

/-- A function of excluded weight is constant on the subgroup. -/
theorem eval_excluded {P : AddSubsemigroup (I → ℤ)} {A : CommAlgCat.{u} (CommRingCat.of k)}
    {u : F.obj A} (hu : u ∈ weightSubgroup e σ P A) {m : I → ℤ} (hm : m ∉ P)
    {f : B} (hf : IsHomogeneous e σ m f) : coord e u f = coord e (1 : F.obj A) f := by
  have h := (mem_weightSubgroup e σ P _).1 hu f m hm
  rw [hf.comp_self] at h
  rw [coord_one]
  exact h

/-- A tangent vector in the given weight belongs to the cut subgroup. -/
theorem mem_of_tangent (hr : 0 < r) {Z : F.obj (dualTest k)}
    (hZ : F.map (dualReduction (baseTest k)) Z = 1) (hw : IsWeightTangent σ (r • a) Z) :
    Z ∈ weightSubgroup e σ (cyclicTail a r) (dualTest k) := by
  refine (mem_weightSubgroup e σ _ _).2 fun f m hm => ?_
  have hne : m ≠ r • a := fun h => hm ⟨r, le_rfl, hr, h.symm⟩
  rw [coord_eq_of_reduction e hZ, snd_comp_eq_zero_of_isWeightTangent e σ hw f hne,
    TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.algebraMap_eq_inl']

/-- The chosen point matches every homogeneous function through degree `r`,
including the constant term. -/
theorem match_point [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]
    (ha : a ≠ 0) (hr : 0 < r) {Z : F.obj (dualTest k)}
    (hZ : F.map (dualReduction (baseTest k)) Z = 1) (hw : IsWeightTangent σ (r • a) Z) :
    ∃ u ∈ weightSubgroup e σ (cyclicTail a r) (baseTest k),
      ∀ m : ℤ, m ≤ r → ∀ f : B, IsHomogeneous e σ (m • a) f →
        coord e u f = coord e (1 : F.obj (baseTest k)) f + (coord e Z f).snd := by
  have hZ' := mem_of_tangent e σ hr hZ hw
  obtain ⟨u, hu, h⟩ := exists_point e σ ha hr Z hZ'
  refine ⟨u, hu, fun m hm f hf => ?_⟩
  rcases hm.eq_or_lt with rfl | hlt
  · rw [natCast_zsmul] at hf
    have h0 := counit_comp e σ (r • a) f
    rw [hf.comp_self, ite_eq_right (nsmul_ne_zero_of_pos ha hr)] at h0
    rw [h f hf, coord_one, AlgHom.comp_apply, h0, map_zero, zero_add]
  · have hnot : m • a ∉ cyclicTail a r := by
      rintro ⟨n, hn, -, he⟩
      rw [← natCast_zsmul] at he
      have : (n : ℤ) = m := smul_left_injective ℤ ha he
      omega
    rw [eval_excluded e σ hu hnot hf, eval_excluded e σ hZ' hnot hf]
    simp only [coord_one, AlgHom.comp_apply, Algebra.ofId_apply,
      TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl, add_zero]

end Model

section Source

variable {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  [IsAffine H.X.left] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)

/-- Agreement of all homogeneous functions up to degree `r` with their
first-order evaluations. -/
def Matches (u : rationalPoints H) (z : Additive (lieKernel H k)) (r : ℤ) : Prop :=
  ∀ m : ℤ, m ≤ r → ∀ f : AffineCoordinates.algebra H,
    IsHomogeneous (AffineCoordinates.corepresentation H) (cocharModelAction H χ)
      (m • idExponent (k := k)) f →
    coord (AffineCoordinates.corepresentation H)
        (modelPoint H (baseTest k) (AffineWeil.sectionsCoeffEquiv k H u)) f =
      coord (AffineCoordinates.corepresentation H) (1 : (AffineCoordinates.functor H).obj
        (baseTest k)) f +
      (coord (AffineCoordinates.corepresentation H)
        (modelPoint H (dualTest k) z.toMul.val) f).snd

variable [Smooth H.X.hom]

/-- Every unipotent point has the identity's coordinates in nonpositive weights. -/
theorem matches_zero (u : rationalPoints H) (hu : u ∈ (Dynamic.unipotent χ).rationalPoints) :
    Matches χ u 0 0 := by
  intro m hm f hf
  have h := (mem_unipotent_iff_modelPoint H χ (A := baseTest k)
    (AffineWeil.sectionsCoeffEquiv k H u)).1
    (SubgroupFunctor.comp_mem _ (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom hu)
  have hnot : m • idExponent (k := k) ∉ cyclicTail (idExponent (k := k)) 1 := by
    rintro ⟨n, hn, -, he⟩
    rw [← natCast_zsmul] at he
    have : (n : ℤ) = m := smul_left_injective ℤ idExponent_ne_zero he
    omega
  rw [eval_excluded _ _ h hnot hf]
  simp only [toMul_zero, OneMemClass.coe_one, map_one, coord_one, AlgHom.comp_apply,
    Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl, add_zero]

/-- A single rational unipotent point realizes a prescribed weight vector
on all functions of degree at most its weight. -/
theorem exists_matches (r : ℕ) (hr : 0 < r) (z : Additive (lieKernel H k))
    (hz : z ∈ weightSpace χ (Gm.powerHom _ r)) :
    ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, Matches χ u z r := by
  let e := AffineCoordinates.corepresentation H
  let ψ := AffineCoordinates.groupSchemeIso H
  let φ := splitTorus.gmIso (Spec (CommRingCat.of k))
  let Z := modelPoint H (dualTest k) z.toMul.val
  have ht : IsWeightTangent (cocharModelAction H χ) (r • idExponent (k := k)) Z := by
    rw [← RelativeRoot.actionWeightSpace_conjugation, RelativeRoot.mem_actionWeightSpace_iff] at hz
    have h := (RelativeRoot.mem_actionEigenvectors_iff e ψ φ (AutomorphicAction.conjugation χ)
      (Gm.powerHom _ r) z).1 hz
    rw [Gm.powerHom_apply, natCast_zsmul, map_nsmul] at h
    exact h
  have := AffineCoordinates.formallySmooth_algebra H inferInstance
  have := AffineCoordinates.finiteType_algebra H inferInstance
  obtain ⟨v, hv, h⟩ := match_point e (cocharModelAction H χ) idExponent_ne_zero hr
    (Z := Z) (RelativeRoot.lieCoords_reduction e ψ z.toMul) ht
  let x := (modelPointEquiv H (baseTest k)).symm v
  have hx : modelPoint H (baseTest k) x = v := modelPoint_modelPointEquiv_symm H _ _
  refine ⟨(AffineWeil.sectionsCoeffEquiv k H).symm x, ?_, ?_⟩
  · have hmem : x ∈ (Dynamic.unipotent χ).carrier _ := by
      rw [mem_unipotent_iff_modelPoint H χ (A := baseTest k), hx]
      refine (mem_weightSubgroup _ _ _ _).2 fun f m hm => (mem_weightSubgroup _ _ _ _).1 hv f m ?_
      rintro ⟨n, hn, hn0, he⟩
      exact hm ⟨n, hn0, hn0, he⟩
    exact SubgroupFunctor.comp_mem _ (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).inv hmem
  · intro m hm f hf
    rw [MulEquiv.apply_symm_apply, hx]
    exact h m hm f hf

end Source

variable {H G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {d : ℕ}

section Basis

variable [LocallyOfFiniteType G.X.hom]
  (b : Module.Basis (Fin d) k (Additive (lieKernel G k)))

theorem equiv_constant (A : CommAlgCat.{u} (CommRingCat.of k))
    (Y : Additive (lieKernel G k)) (i : Fin d) :
    (Lie.finiteCoordinatesOfBasis G b).equiv A (lieKernelMapLinear G (Algebra.ofId k A) Y) i =
      algebraMap k A (b.repr Y i) := by
  rw [← one_smul A (lieKernelMapLinear G (Algebra.ofId k A) Y), ← Lie.kernelScalarExtension_tmul]
  simp only [Lie.finiteCoordinatesOfBasis, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

theorem equiv_base (Y : Additive (lieKernel G k)) (i : Fin d) :
    (Lie.finiteCoordinatesOfBasis G b).equiv (baseTest k) Y i = b.repr Y i := by
  have hid := congrFun ((Lie.finiteCoordinatesOfBasis G b).naturality
    (CommAlgCat.ofHom (Algebra.ofId (CommRingCat.of k) k)) Y) i
  exact hid.symm.trans (equiv_constant b (baseTest k) Y i)

/-- In coordinates dual to a homogeneous basis, conjugation scales the
output coordinate by the corresponding character over every test algebra. -/
theorem equiv_weight (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (v : Fin d → ℤ)
    (hb : ∀ i, b i ∈ weightSpace ν (Gm.powerHom _ (v i)))
    (A : CommAlgCat.{u} (CommRingCat.of k))
    (s : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A)
    (V : Additive (lieKernel G A)) (i : Fin d) :
    (Lie.finiteCoordinatesOfBasis G b).equiv A (adjoint G A (s ≫ ν.hom.hom) V) i =
      (Lie.characterValue (Gm.powerHom _ (v i)) s : A) *
        (Lie.finiteCoordinatesOfBasis G b).equiv A V i := by
  let c := Lie.finiteCoordinatesOfBasis G b
  rw [← (c.baseChangeBasis b A).sum_repr V]
  simp only [map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c.baseChangeBasis_apply, map_smul, (mem_weightSpace.mp (hb j)) A s]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, equiv_constant]
  by_cases h : i = j
  · subst j
    exact mul_left_comm _ _ _
  · simp [h]

end Basis

section Coefficients

variable (ρ : H ⟶ G) (c : Lie.FiniteCoordinates G d)
  (Y : Additive (lieKernel G k)) (i : Fin d)

/-- A matrix coefficient of the adjoint orbit map, with arbitrary input vector. -/
def coefficient (A : CommAlgCat.{u} (CommRingCat.of k)) (x : H.affinePoints A) : A :=
  c.equiv A (adjoint G A (x ≫ ρ.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) Y)) i

theorem coefficient_naturality {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B)
    (x : H.affinePoints A) :
    f.hom (coefficient ρ c Y i A x) =
      coefficient ρ c Y i B ((algSpec (CommRingCat.of k)).map f.op ≫ x) := by
  have h := congrFun (c.naturality f
    (adjoint G A (x ≫ ρ.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) Y))) i
  rw [adjoint_naturality G f.hom, Lie.lieKernelMapLinear_base, Lie.affineMap_apply] at h
  unfold coefficient
  rw [Category.assoc]
  exact h.symm

theorem exists_coefficient [IsAffine H.X.left] :
    ∃ f : AffineCoordinates.algebra H,
      ∀ (A : CommAlgCat.{u} (CommRingCat.of k)) (x : H.affinePoints A),
        coord (AffineCoordinates.corepresentation H) (modelPoint H A x) f =
          coefficient ρ c Y i A x := by
  let e := AffineCoordinates.corepresentation H
  let p := (modelPointEquiv H _).symm (Corepresented.univ e)
  refine ⟨coefficient ρ c Y i _ p, fun A x => ?_⟩
  let g : AffineCoordinates.algebra H ⟶ A :=
    CommAlgCat.ofHom (coord e (modelPoint H A x))
  have hp : (algSpec (CommRingCat.of k)).map g.op ≫ p = x := by
    apply modelPoint_injective H A
    rw [modelPoint_naturality, show modelPoint H _ p = Corepresented.univ e from
      modelPoint_modelPointEquiv_symm H _ _]
    apply coord_injective e
    rw [coord_map, coord_univ, AlgHom.comp_id]
    rfl
  exact (coefficient_naturality ρ c Y i g p).trans (congrArg (coefficient ρ c Y i A) hp)

end Coefficients

section Weights

theorem power_value {A : CommAlgCat.{u} (CommRingCat.of k)}
    (t : PUnit.{u + 1} → Aˣ) (m : ℤ) :
    Lie.characterValue (Gm.powerHom _ m)
      (AutomorphicAction.torusPoint (splitTorus.gmIso (Spec (CommRingCat.of k))) t) =
    splitTorus.exponentValue _ t (Multiplicative.ofAdd (m • idExponent (k := k))) := by
  let φ := splitTorus.gmIso (Spec (CommRingCat.of k))
  have h := TorusActionCoordinates.characterValue_torusPoint φ (A := A) t
    (characterExponents φ (Gm.powerHom _ m))
  rw [RelativeRoot.characterEquiv_characterExponents, Gm.powerHom_apply, map_zsmul] at h
  rw [Gm.powerHom_apply]
  exact h

variable [LocallyOfFiniteType G.X.hom] (ρ : H ⟶ G)
  (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
  (b : Module.Basis (Fin d) k (Additive (lieKernel G k)))
  (v : Fin d → ℤ)
  (hb : ∀ i, b i ∈ weightSpace (χ ≫ ρ) (Gm.powerHom _ (v i)))
  (w : ℤ) (Y : Additive (lieKernel G k))
  (hY : Y ∈ weightSpace (χ ≫ ρ) (Gm.powerHom _ w)) (i : Fin d)

include hb hY in
theorem coefficient_conjugation (A : CommAlgCat.{u} (CommRingCat.of k))
    (s : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A) (x : H.affinePoints A) :
    (Lie.characterValue (Gm.powerHom _ w) s : A) *
      coefficient ρ (Lie.finiteCoordinatesOfBasis G b) Y i A
        ((AutomorphicAction.conjugation χ).act s x) =
    (Lie.characterValue (Gm.powerHom _ (v i)) s : A) *
      coefficient ρ (Lie.finiteCoordinatesOfBasis G b) Y i A x := by
  have hx : (((AutomorphicAction.conjugation χ).act s x) ≫ ρ.hom.hom) *
      (s ≫ (χ ≫ ρ).hom.hom) = (s ≫ (χ ≫ ρ).hom.hom) * (x ≫ ρ.hom.hom) := by
    rw [AutomorphicAction.conjugation_act, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc, ← Grp.comp_hom_hom, inv_mul_cancel_right]
  let c := Lie.finiteCoordinatesOfBasis G b
  have hen (a : A) (V : Additive (lieKernel G A)) :
      a * c.equiv A V i = c.equiv A (a • V) i := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  unfold coefficient
  rw [hen, ← map_smul, ← (mem_weightSpace.mp hY) A s, ← Module.End.mul_apply,
    ← map_mul, hx, map_mul, Module.End.mul_apply, equiv_weight b (χ ≫ ρ) v hb]

include hb hY in
theorem homogeneous_coefficient [IsAffine H.X.left] (f : AffineCoordinates.algebra H)
    (hf : ∀ (A : CommAlgCat.{u} (CommRingCat.of k)) (x : H.affinePoints A),
      coord (AffineCoordinates.corepresentation H) (modelPoint H A x) f =
        coefficient ρ (Lie.finiteCoordinatesOfBasis G b) Y i A x) :
    IsHomogeneous (AffineCoordinates.corepresentation H) (cocharModelAction H χ)
      ((v i - w) • idExponent (k := k)) f := by
  refine (isHomogeneous_iff_coord_act _ _ _ _).2 ?_
  intro A t x
  obtain ⟨x, rfl⟩ := modelPoint_surjective H A x
  let φ := splitTorus.gmIso (Spec (CommRingCat.of k))
  let e := splitTorus.exponentValue _ t
  let a := idExponent (k := k)
  have h := coefficient_conjugation ρ χ b v hb w Y hY i A (AutomorphicAction.torusPoint φ t) x
  rw [power_value (A := A) t w, power_value (A := A) t (v i)] at h
  rw [cocharModelAction, modelAction_act_modelPoint, hf, hf]
  apply (e (Multiplicative.ofAdd (w • a))).isUnit.mul_left_cancel
  refine h.trans ?_
  rw [mul_left_comm, ← Units.val_mul, ← map_mul, ← ofAdd_add, ← add_smul,
    show w + (v i - w) = v i by omega, mul_comm]

variable [IsAffineHom H.X.hom] [IsAffine H.X.left]
  {u : rationalPoints H} {z : Additive (lieKernel H k)} {r : ℤ}

include hb hY in
theorem low_coordinate (hm : Matches χ u z r) (hi : v i ≤ w + r) :
    b.repr (rationalPoints.map ρ u • Y - Y - ⁅Lie.targetMapLinear ρ k z, Y⁆) i = 0 := by
  let c := Lie.finiteCoordinatesOfBasis G b
  obtain ⟨f, hf⟩ := exists_coefficient ρ c Y i
  have h := hm (v i - w) (by omega) f (homogeneous_coefficient ρ χ b v hb w Y hY i f hf)
  have he (x : rationalPoints H) :
      coord (AffineCoordinates.corepresentation H)
        (modelPoint H (baseTest k) (AffineWeil.sectionsCoeffEquiv k H x)) f =
        b.repr (rationalPoints.map ρ x • Y) i :=
    (hf _ _).trans ((eval_rational ρ c x Y i).trans (equiv_base b _ i))
  have h1 := he 1
  rw [map_one, map_one, map_one, one_smul] at h1
  have hz :
      (coord (AffineCoordinates.corepresentation H)
        (modelPoint H (dualTest k) z.toMul.val) f).snd =
        b.repr ⁅Lie.targetMapLinear ρ k z, Y⁆ i := by
    rw [hf]
    exact (eval_tangent ρ c z Y i).trans (equiv_base b _ i)
  rw [he, h1, hz] at h
  rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, h, add_sub_cancel_left, sub_self]

theorem of_matches (hm : Matches χ u z r) (w : ℤ)
    (Y : Additive (lieKernel G k)) (hY : Y ∈ weightSpace (χ ≫ ρ) (Gm.powerHom _ w)) :
    rationalPoints.map ρ u • Y - Y - ⁅Lie.targetMapLinear ρ k z, Y⁆ ∈
      weightAtLeast (χ ≫ ρ) (w + r + 1) := by
  let q := (Lie.finiteCoordinates G).homogeneousBasis (T := Gm (Spec (CommRingCat.of k)))
    isSplitTorus_gm (AutomorphicAction.conjugation ρ) χ
  choose v hv using fun i => Gm.powerHom_surjective k (q.weight i)
  have hb : ∀ i, q.basis i ∈ weightSpace (χ ≫ ρ) (Gm.powerHom _ (v i)) := by
    intro i
    rw [hv, ← AutomorphicAction.lieWeightSpace_conjugation]
    exact q.mem_weight i
  rw [← q.basis.sum_repr (rationalPoints.map ρ u • Y - Y - ⁅Lie.targetMapLinear ρ k z, Y⁆)]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : v i ≤ w + r
  · rw [low_coordinate ρ χ q.basis v hb w Y hY i hm hi, zero_smul]
    exact Submodule.zero_mem _
  · have hle : weightSpace (χ ≫ ρ) (Gm.powerHom _ (v i)) ≤
        weightAtLeast (χ ≫ ρ) (w + r + 1) :=
      le_iSup_of_le (v i) (le_iSup_of_le (show w + r + 1 ≤ v i by omega) le_rfl)
    exact Submodule.smul_mem _ _ (hle (hb i))

end Weights

end Expansion

/-- First-order adjoint expansion for the dynamic unipotent subgroup. -/
theorem adjointUnipotentExpansionStatement : AdjointUnipotentExpansionStatement.{u} := by
  intro k _ H G _ _ _ _ ρ χ
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  constructor
  · intro u hu w Y hY
    simpa only [map_zero, zero_lie, sub_zero, add_zero] using
      Expansion.of_matches ρ χ (Expansion.matches_zero χ u hu) w Y hY
  · intro j hj z hz
    have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    obtain ⟨u, hu, hm⟩ := Expansion.exists_matches χ j.toNat (by omega) z (by rwa [hj'])
    rw [hj'] at hm
    exact ⟨u, hu, Expansion.of_matches ρ χ hm⟩

end Langlands.Endoscopy.Weighted.GradedNilpotent
