import Langlands.Stabilization.Geometric.Descent.WeylIntegralityLocal
import Langlands.Stabilization.Geometric.WeylBaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.CoefficientPoints
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Integrality of the generalized Weyl polynomial at one place: proof -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison

section Lattice

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [Module.Finite K V]

/-- An endomorphism of a finite-dimensional vector space preserving a lattice over a principal
ideal domain has its characteristic polynomial defined over that domain. -/
theorem charpoly_coeff_mem_range_of_isLattice (Λ : Submodule R V) [Λ.IsLattice K]
    (f : V →ₗ[K] V) (hf : ∀ v ∈ Λ, f v ∈ Λ) (n : ℕ) :
    f.charpoly.coeff n ∈ (algebraMap R K).range := by
  classical
  let b := Module.Free.chooseBasis R Λ
  let B := b.extendOfIsLattice K
  let g : Λ →ₗ[R] Λ := (f.restrictScalars R).restrict hf
  have hrepr : ∀ (v : Λ) (j : Module.Free.ChooseBasisIndex R Λ),
      B.repr (v : V) j = algebraMap R K (b.repr v j) := by
    intro v j
    have hv : (v : V) = ∑ i, algebraMap R K (b.repr v i) • B i := by
      calc (v : V) = ((∑ i, b.repr v i • b i : Λ) : V) := by rw [b.sum_repr v]
        _ = ∑ i, algebraMap R K (b.repr v i) • B i := by
          rw [Submodule.coe_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Submodule.coe_smul_of_tower, Module.Basis.extendOfIsLattice_apply, algebraMap_smul]
    rw [hv, B.repr_sum_self]
  have hmat : LinearMap.toMatrix B B f = (LinearMap.toMatrix b b g).map (algebraMap R K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      Module.Basis.extendOfIsLattice_apply]
    exact hrepr (g (b j)) i
  rw [← LinearMap.charpoly_toMatrix f B, hmat, Matrix.charpoly_map, Polynomial.coeff_map]
  exact ⟨_, rfl⟩

end Lattice

section Points

variable {L : Type u} [Field L] {X : GroupScheme (Spec (CommRingCat.of L))}

/-- The coefficient point of a rational point is its composite with the structure map. -/
theorem toUnit_comp_eq_sectionsCoeffEquiv (y : rationalPoints X) :
    toUnit ((algSpec (CommRingCat.of L)).obj (Opposite.op (CommAlgCat.of L L))) ≫ y =
      AffineWeil.sectionsCoeffEquiv L X y := by
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left,
    show ∀ T : Over (Spec (CommRingCat.of L)), (toUnit T).left = T.hom from fun T => by simp]
  change Spec.map (𝟙 (CommRingCat.of L)) ≫ y.left = _
  simp

end Points

section Image

variable {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {G Q : GroupScheme (Spec (CommRingCat.of L))}

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The differential of a homomorphism intertwines the adjoint actions. -/
theorem genericLie_map_adjoint [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom] (f : G ⟶ Q)
    (c : rationalPoints G) (Y : GenericLie ↥𝒪[L] G) :
    GenericLie.map ↥𝒪[L] f (GenericLie.adjoint ↥𝒪[L] c Y) =
      GenericLie.adjoint ↥𝒪[L] (rationalPoints.map f c) (GenericLie.map ↥𝒪[L] f Y) := by
  rw [GenericLie.map_apply, GenericLie.adjoint_apply, GenericLie.adjoint_apply,
    GenericLie.map_apply]
  simp only [LinearEquiv.apply_symm_apply]
  rw [lieKernelHomLinear_adjoint]
  congr 2

/-- The image of the Lie lattice of a smooth model under a smooth homomorphism is a lattice. -/
theorem isLattice_map_lieLattice [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]
    (M : LocalFieldIntegralModel L G) (hM : M.IsSmooth) (f : G ⟶ Q)
    (hf : Function.Surjective (Lie.targetMapLinear f L)) :
    (M.lieLattice.map (GenericLie.map ↥𝒪[L] f)).IsLattice L := by
  have := IntegralModel.lieLattice_isLattice hM
  let φ : GenericLie ↥𝒪[L] G →ₗ[L] GenericLie ↥𝒪[L] Q :=
    ((GenericLie.equiv ↥𝒪[L] Q).symm.toLinearMap.comp (Lie.targetMapLinear f L)).comp
      (GenericLie.equiv ↥𝒪[L] G).toLinearMap
  have hφ : ∀ Y, GenericLie.map ↥𝒪[L] f Y = φ Y := fun _ => rfl
  refine ⟨Submodule.IsLattice.fg.map _, ?_⟩
  have hset : ((M.lieLattice.map (GenericLie.map ↥𝒪[L] f) : Submodule ↥𝒪[L] _) :
      Set (GenericLie ↥𝒪[L] Q)) = φ '' (M.lieLattice : Set (GenericLie ↥𝒪[L] G)) := by
    ext Y
    simp [hφ]
  rw [hset, Submodule.span_image, Submodule.IsLattice.span_eq_top, Submodule.map_top,
    LinearMap.range_eq_top]
  exact hf

end Image

/-- Integrality of the generalized Weyl polynomial at one place. -/
theorem weylIntegrality : LocalWeylIntegralityStatement.{u} := by
  intro k _ _ L _ _ _ _ _ Z G Q i q h M hM x g hx n
  let Gx := baseChanged k L G
  let Qx := baseChanged k L Q
  let qx : Gx ⟶ Qx := (GroupScheme.baseChange (baseMap k L)).map q
  have hQx : IsConnectedReductive Qx := connectedReductiveFieldExtensionStatement k L Q h.target
  have : IsAffineHom Gx.X.hom := M.generic_isAffineHom
  have : IsAffineHom Qx.X.hom := hQx.isAffineHom
  -- smoothness of the quotient map
  have hqs : Smooth q.hom.hom.left := by
    have : IsClosedImmersion i.hom.hom.left := h.closed
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    have hZ : IsConnectedReductive Z.toGrp :=
      h.induced.isTorus.isConnectedReductive_of_fieldSplitting
    have := h.source.isAffineHom
    have := h.target.isAffineHom
    exact h.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ hZ.smooth
  have hqxs : Smooth qx.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Smooth) (baseMap k L) q.hom.hom hqs
  -- the conjugate in the integral points
  obtain ⟨c, hc, hceq⟩ := Subgroup.mem_map.mp hx
  set c' := (baseChangeCoeffEquiv k L G).symm c with hc'
  have hc'M : c' ∈ M.integralPoints := (IntegralModel.mem_coefficientIntegralPoints_iff k L M c).mp hc
  set g' := (baseChangeCoeffEquiv k L G).symm g with hg'
  let y := rationalExtend k L Q x
  have hmap : ∀ a : rationalPoints Gx, baseChangeCoeffEquiv k L Q (rationalPoints.map qx a) =
      G.affinePointsTarget q (CommAlgCat.of k L) (baseChangeCoeffEquiv k L G a) :=
    fun a => baseChangeCoeffEquiv_map k L q a
  have hconj : rationalPoints.map qx c' =
      rationalPoints.map qx g' * y * (rationalPoints.map qx g')⁻¹ := by
    apply (baseChangeCoeffEquiv k L Q).injective
    rw [map_mul, map_mul, map_inv, hmap, hmap, hc', hg', MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalExtend, hceq]
  -- localization and conjugation invariance of the Weyl polynomial
  have hloc : weylPolynomial hQx y = (weylPolynomial h.target x).map (algebraMap k L) := by
    have := weylPolynomial_localize h.target hQx (Iso.refl Qx) x
    rwa [show rationalPoints.map (Iso.refl Qx).hom (rationalExtend k L Q x) = y by
      rw [rationalPoints.map_apply]; exact Category.comp_id _] at this
  have hw : weylPolynomial hQx y = weylPolynomial hQx (rationalPoints.map qx c') := by
    rw [hconj, weylPolynomial_conj]
  -- the lattice
  have hM' : M.IsSmooth := hM.smooth
  let Λ := M.lieLattice.map (GenericLie.map ↥𝒪[L] qx)
  have : Λ.IsLattice L := isLattice_map_lieLattice M hM' qx
    (Lie.targetMapLinear_surjective_of_smooth qx L hqxs)
  let z := rationalPoints.map qx c'
  have := hQx.smooth
  have : Module.Finite L (GenericLie ↥𝒪[L] Qx) :=
    inferInstanceAs (Module.Finite L (Additive (lieKernel Qx L)))
  let fL : GenericLie ↥𝒪[L] Qx →ₗ[L] GenericLie ↥𝒪[L] Qx :=
    ((GenericLie.equiv ↥𝒪[L] Qx).symm.toLinearMap.comp
      (adjoint Qx L (AffineWeil.sectionsCoeffEquiv L Qx z) - 1)).comp
      (GenericLie.equiv ↥𝒪[L] Qx).toLinearMap
  have hfL : ∀ v ∈ Λ, fL v ∈ Λ := by
    rintro _ ⟨Y, hY, rfl⟩
    have h1 : fL (GenericLie.map ↥𝒪[L] qx Y) =
        GenericLie.adjoint ↥𝒪[L] z (GenericLie.map ↥𝒪[L] qx Y) - GenericLie.map ↥𝒪[L] qx Y :=
      rfl
    rw [h1, ← genericLie_map_adjoint]
    exact Λ.sub_mem ⟨_, M.adjoint_mem_lieLattice hc'M hY, rfl⟩ ⟨Y, hY, rfl⟩
  have hchar : weylPolynomial hQx z = fL.charpoly := by
    unfold weylPolynomial
    rw [toUnit_comp_eq_sectionsCoeffEquiv]
    rfl
  obtain ⟨r, hr⟩ := charpoly_coeff_mem_range_of_isLattice Λ fL hfL n
  have hcoeff : algebraMap k L ((weylPolynomial h.target x).coeff n) = (r : L) := by
    rw [← Polynomial.coeff_map, ← hloc, hw, hchar, ← hr]
    rfl
  rw [hcoeff]
  exact r.2

end Langlands.Stabilization.Geometric.Descent
