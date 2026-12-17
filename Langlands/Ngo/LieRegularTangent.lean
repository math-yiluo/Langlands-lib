import Langlands.Ngo.LieRegularRank
import Langlands.AlgebraicGeometry.FlatCodimensionProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.SimplyConnected.FactorialBoundaryChart
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.StabilizerTransportProof

/-! # Bounding dimensions of adjoint stabilizers by tangent dimensions -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open scoped Langlands.GroupScheme.Lie.FieldLie
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem coheight_unit_le_finrank :
    let e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X := 1
    (Order.coheight (e.left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) ≤
      (Module.finrank k (Additive (lieKernel G k)) : WithBot ℕ∞) := by
  let e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X := 1
  let R := G.X.left.presheaf.stalk (e.left (IsLocalRing.closedPoint k))
  let : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  dsimp only
  rw [← ringKrullDim_stalk_eq_coheight, finrank_kernel_eq_cotangent G]
  have h := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h
  exact h

private theorem coheight_point_le_finrank
    (g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) :
    (Order.coheight (g.left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) ≤
      (Module.finrank k (Additive (lieKernel G k)) : WithBot ℕ∞) := by
  let e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X := 1
  let l := SplitFactorial.leftTranslation (G := G) g
  have he : e ≫ l = g := by
    rw [show l = SplitFactorial.leftTranslation (G := G) g from rfl, SplitFactorial.comp_leftTranslation,
      toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, mul_one]
  let : IsIso l.left := inferInstanceAs (IsIso ((Over.forget _).map l))
  rw [← he]
  exact le_trans (WithBot.coe_le_coe.mpr
    (Langlands.AlgebraicGeometry.coheight_apply_le_of_flat l.left
      (e.left (IsLocalRing.closedPoint k)))) (coheight_unit_le_finrank G)

/-- The tangent dimension at the identity bounds the dimension of the whole
affine group, including when the group is singular or disconnected. -/
theorem topologicalKrullDim_le_finrank :
    topologicalKrullDim G.X.left ≤
      (Module.finrank k (Additive (lieKernel G k)) : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun C => ?_
  let x := (irreducibleSetEquivPoints (α := G.X.left)) C
  rw [← Order.coheight_orderIso (irreducibleSetEquivPoints (α := G.X.left))]
  let K := G.X.left.residueField x
  let s := G.X.left.fromSpecResidueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ G.X.hom)
  let : Algebra k K := φ.hom.toAlgebra
  let b := algebraBaseMap k K
  let H := (GroupScheme.baseChange b).obj G
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom (pullback.snd _ _))
  let : LocallyOfFiniteType H.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  let : Flat b := (fieldExtension_fpqc k K).2.1
  let f := pullback.fst G.X.hom b
  let g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H.X :=
    Over.homMk (pullback.lift s (𝟙 _) (by rw [Category.id_comp]; exact hφ.symm))
      (pullback.lift_snd _ _ _)
  have hx : f (g.left (IsLocalRing.closedPoint K)) = x := by
    change (pullback.lift s _ _ ≫ pullback.fst _ _) _ = _
    rw [pullback.lift_fst, Scheme.fromSpecResidueField_apply]
  have h := Langlands.AlgebraicGeometry.coheight_apply_le_of_flat f
    (g.left (IsLocalRing.closedPoint K))
  rw [hx] at h
  refine (WithBot.coe_le_coe.mpr h).trans ((coheight_point_le_finrank H g).trans ?_)
  rw [(kernelBaseChangeLinearEquiv k K G K).finrank_eq,
    ← (kernelScalarExtension G K).finrank_eq, Module.finrank_baseChange]

set_option maxRecDepth 3000 in
theorem lie_centralizer_le_ker_ad (X : Additive (lieKernel G k)) :
    elementCentralizerLie G X.toMul ≤ LinearMap.ker (LieAlgebra.ad k _ X) := by
  intro Y hY
  let c := finiteCoordinates G
  have hz := (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp hY
  apply LinearMap.mem_ker.mpr
  change ⁅X, Y⁆ = 0
  let e := c.equiv (.of (CommRingCat.of k) k)
  have hbr : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [e.map_zero, ← hbr]
  exact hz

theorem dimension_le_ker_ad_of_represents (X : Additive (lieKernel G k))
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (i : H ⟶ G)
    (h : (elementCentralizer G X.toMul).IsRepresentedBy i) :
    topologicalKrullDim H.X.left ≤
      (Module.finrank k (LinearMap.ker (LieAlgebra.ad k _ X)) : WithBot ℕ∞) := by
  let : Mono i.hom.hom := h.1
  have hi : Function.Injective (targetMapLinear i k) := by
    intro x y hxy
    exact congrArg Additive.ofMul (lieKernelHom_injective (A := k) i
      (congrArg Additive.toMul hxy))
  have hle := lie_centralizer_le_ker_ad G X
  rw [elementCentralizerLie, SubgroupFunctor.lie_eq_range _ k i h] at hle
  refine (topologicalKrullDim_le_finrank H).trans ?_
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi] at hdim
  exact_mod_cast hdim

end Langlands.GroupScheme.Lie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (b : SchemeAction G (Lie.vectorScheme G))
  (hb : Lie.RepresentsAdjoint G b) {K : Type u} [Field K] [Algebra k K]

theorem affine_fibreGroup (v : Additive (lieKernel G K)) :
    IsAffineHom (fibreGroup b (Lie.vectorPoints G K v)).X.hom := by
  let H := (GroupScheme.baseChange
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).hom).obj G
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom (pullback.snd _ _))
  exact (isClosedSubgroup_fibreInclusion b (Lie.vectorPoints G K v)).isAffineHom

set_option maxRecDepth 3000 in
include hb in
/-- A tangent upper bound on the scheme-theoretic stabilizer at a field point. -/
theorem stabilizerDimension_le_ker_ad [LocallyOfFiniteType G.X.hom]
    (v : Additive (lieKernel G K)) (t : Spec (CommRingCat.of K)) :
    topologicalKrullDim ((stabProj b).left.fiber ((Lie.vectorPoints G K v).left t)) ≤
      (Module.finrank K (LinearMap.ker (LieAlgebra.ad K _ v)) : WithBot ℕ∞) := by
  let x := Lie.vectorPoints G K v
  let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom (pullback.snd _ _))
  let : LocallyOfFiniteType H.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  let : IsAffineHom (fibreGroup b x).X.hom := affine_fibreGroup b v
  let i := fibreInclusion b x
  let : LocallyOfFiniteType (fibreGroup b x).X.hom := by
    let : IsClosedImmersion i.hom.hom.left := isClosedSubgroup_fibreInclusion b x
    rw [← Over.w i.hom.hom]
    change LocallyOfFiniteType (i.hom.hom.left ≫ H.X.hom)
    infer_instance
  let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  rw [← fibreDimension b x t]
  let e := Lie.kernelBaseChangeLieEquiv k K G
  have h := ((Lie.adjointElementStabilizer G b hb).2 K v.toMul).1
  refine (Lie.dimension_le_ker_ad_of_represents H (e.symm v) i h).trans ?_
  let : FiniteDimensional K (Additive (lieKernel G K)) := e.toLinearEquiv.finiteDimensional
  have hle : (LinearMap.ker (LieAlgebra.ad K _ (e.symm v))).map e.toLinearEquiv.toLinearMap ≤
      LinearMap.ker (LieAlgebra.ad K _ v) := by
    rintro _ ⟨y, hy, rfl⟩
    change ⁅e.symm v, y⁆ = 0 at hy
    change ⁅v, e y⁆ = 0
    have hy' := congrArg e hy
    rw [e.map_lie, e.apply_symm_apply] at hy'
    exact hy'.trans e.toLinearEquiv.map_zero
  have hd := Submodule.finrank_mono hle
  rw [LinearEquiv.finrank_map_eq] at hd
  exact Nat.cast_le.mpr hd

private theorem fixed_smul_after_map {A : Type u} [CommRing A] [Algebra k A]
    (f : K →ₐ[k] A) (u : Module.End A (Additive (lieKernel G A)))
    (v : Additive (lieKernel G K)) (c : K)
    (h : u (lieKernelMapLinear G f v) = lieKernelMapLinear G f v) :
    u (lieKernelMapLinear G f (c • v)) = lieKernelMapLinear G f (c • v) := by
  rw [(lieKernelMapLinear G f).map_smulₛₗ, u.map_smul, h]

private theorem dim_le_of_affine_ranges {H B C : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom B.X.hom] {i : B ⟶ H} (hi : IsClosedSubgroup i) (j : C ⟶ H)
    (h : ∀ (A : Type u) [CommRing A] [Algebra K A] (g : Lie.AffinePoints H A),
      g ∈ (SubgroupFunctor.range i).carrier _ → g ∈ (SubgroupFunctor.range j).carrier _) :
    topologicalKrullDim B.X.left ≤ topologicalKrullDim C.X.left := by
  let : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  apply dim_le_of_closed_subgroup hi j
  intro A _ _ a
  exact h A _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)

include hb in
private theorem mem_range_fibre_smul (v : Additive (lieKernel G K)) (c : K)
    (A : Type u) [CommRing A] [Algebra K A]
    (g : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) A)
    (h : g ∈ (SubgroupFunctor.range (fibreInclusion b (Lie.vectorPoints G K v))).carrier _) :
    g ∈ (SubgroupFunctor.range (fibreInclusion b (Lie.vectorPoints G K (c • v)))).carrier _ := by
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he := (((Lie.adjointElementStabilizer G b hb).2 K v.toMul).2 A g).mp h
  apply (((Lie.adjointElementStabilizer G b hb).2 K (c • v).toMul).2 A g).mpr
  exact fixed_smul_after_map (IsScalarTower.toAlgHom k K A)
    (adjoint G A (Lie.affineBaseChangeEquiv k K G A g)) v c he

include hb in
/-- A stabilizer fixes every multiple of its vector. -/
theorem stabilizerDimension_le_smul [LocallyOfFiniteType G.X.hom]
    (v : Additive (lieKernel G K)) (c : K) (t : Spec (CommRingCat.of K)) :
    topologicalKrullDim ((stabProj b).left.fiber ((Lie.vectorPoints G K v).left t)) ≤
      topologicalKrullDim ((stabProj b).left.fiber
        ((Lie.vectorPoints G K (c • v)).left t)) := by
  let x := Lie.vectorPoints G K v
  let y := Lie.vectorPoints G K (c • v)
  let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let : IsAffineHom (fibreGroup b x).X.hom := affine_fibreGroup b v
  rw [← fibreDimension b x t, ← fibreDimension b y t]
  exact dim_le_of_affine_ranges (K := K) (isClosedSubgroup_fibreInclusion b x)
    (fibreInclusion b y) (mem_range_fibre_smul b hb v c)

include hb in
theorem stabilizerDimension_smul [LocallyOfFiniteType G.X.hom]
    (v : Additive (lieKernel G K)) {c : K} (hc : c ≠ 0) (t : Spec (CommRingCat.of K)) :
    topologicalKrullDim ((stabProj b).left.fiber ((Lie.vectorPoints G K (c • v)).left t)) =
      topologicalKrullDim ((stabProj b).left.fiber ((Lie.vectorPoints G K v).left t)) := by
  refine le_antisymm ?_ (stabilizerDimension_le_smul b hb v c t)
  have h := stabilizerDimension_le_smul b hb (c • v) c⁻¹ t
  have hc' : c⁻¹ • c • v = v := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hc'] at h
  exact h

end Langlands.Ngo
