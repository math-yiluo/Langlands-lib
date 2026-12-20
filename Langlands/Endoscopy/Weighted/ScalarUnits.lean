import Langlands.Endoscopy.Weighted.ScalarWeights
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.IntegralModel.SemilinearCoefficientDescent
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.SplitExistence.LieMatrix
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # Lie lattices and weighted units under extension of integral models -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace LeviExtension

variable {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] (E : LeviExtension i j)

/-- Extend the tangent point on dual numbers and apply the ambient identification. -/
def lie : RationalLie.Space G →+ RationalLie.Space G' :=
  (Lie.targetMapLinear E.ambient.hom K).toAddMonoidHom.comp
    (Lie.kernelFieldExtension (K := K) G).toAdditive

omit [IsAffineHom G.X.hom] in
private theorem coeff_extend (x : rationalPoints G) :
    Lie.affineBaseChangeEquiv F K G K
        (AffineWeil.sectionsCoeffEquiv K (baseChanged F K G) (rationalExtend F K G x)) =
      Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G x) := by
  have he (q : Lie.AffinePoints (baseChanged F K G) K) :
      Lie.affineBaseChangeEquiv F K G K q = (affinePointsBaseChangeMulEquiv F K K G).symm q := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, affinePointsBaseChangeMulEquiv_symm_left]
  rw [rationalExtend_eq_baseChangeSectionHom, AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom,
    he, MulEquiv.symm_apply_apply]
  rfl

private theorem extend_smul (x : rationalPoints G) (y : RationalLie.Space G) :
    Additive.ofMul (Lie.kernelFieldExtension (K := K) G (x • y).toMul) =
      adjoint (baseChanged F K G) K (AffineWeil.sectionsCoeffEquiv K _ (rationalExtend F K G x))
        (Additive.ofMul (Lie.kernelFieldExtension (K := K) G y.toMul)) := by
  change (Lie.kernelBaseChangeLinearEquiv F K G K).symm
      (lieKernelMapLinear G (Algebra.ofId F K)
        (adjoint G F (AffineWeil.sectionsCoeffEquiv F G x) y)) =
    adjoint (baseChanged F K G) K (AffineWeil.sectionsCoeffEquiv K _ (rationalExtend F K G x))
      ((Lie.kernelBaseChangeLinearEquiv F K G K).symm
        (lieKernelMapLinear G (Algebra.ofId F K) y))
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply, adjoint_naturality, coeff_extend]

/-- Scalar extension of tangent points is equivariant for scalar extension
of rational points. -/
theorem lie_smul (x : rationalPoints G) (y : RationalLie.Space G) :
    E.lie (x • y) = E.point x • E.lie y := by
  change Lie.targetMapLinear E.ambient.hom K
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G (x • y).toMul)) =
    adjoint G' K (AffineWeil.sectionsCoeffEquiv K G'
      (rationalPoints.map E.ambient.hom (rationalExtend F K G x))) (E.lie y)
  rw [extend_smul, AffineWeil.sectionsCoeffEquiv_target]
  exact SplitExistence.targetMapLinear_adjoint _ _ _ _

variable [ValuativeRel F] [ValuativeRel K]

private theorem iso_lattice {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {B : IntegralModel ↥𝒪[K] K H} {B' : IntegralModel ↥𝒪[K] K G'} {f : H ≅ G'}
    (d : B.Iso B' f) (x : RationalLie.Space H) :
    Lie.targetMapLinear f.hom K x ∈ RationalLie.lattice B' ↔ x ∈ RationalLie.lattice B := by
  constructor
  · intro hx
    rw [← Lie.targetMapLinear_hom_inv f K x]
    exact d.symm.toHom.map_lieLattice_le
      ⟨(GenericLie.equiv ↥𝒪[K] G').symm (Lie.targetMapLinear f.hom K x), hx, rfl⟩
  · intro hx
    exact d.toHom.map_lieLattice_le ⟨(GenericLie.equiv ↥𝒪[K] H).symm x, hx, rfl⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
    {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[K] K G'}
    (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (d : (B.baseChange ↥𝒪[K] K).Iso B' E.ambient)

include hOrd in
omit [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K] in
private theorem intersection (x : F) :
    algebraMap F K x ∈ Set.range (algebraMap ↥𝒪[K] K) ↔ x ∈ Set.range (algebraMap ↥𝒪[F] F) := by
  have h : algebraMap F K x ∈ 𝒪[K] ↔ x ∈ 𝒪[F] := by
    rw [← FML.ord_nonneg_iff_mem_integer, ← FML.ord_nonneg_iff_mem_integer, hOrd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨x, h.mp (hy ▸ y.property)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, h.mpr y.property⟩, rfl⟩

include hOrd d in
omit [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] in
/-- The integral subgroup downstairs is the inverse image of the upper subgroup. -/
theorem point_integral_iff (x : rationalPoints G) :
    E.point x ∈ B'.integralPoints ↔ x ∈ B.integralPoints := by
  rw [← B.mem_integralPoints_rationalExtend_iff ↥𝒪[K] K (intersection hOrd)]
  constructor
  · intro hx
    have he := d.symm.toHom.map_mem_integralPoints hx
    change rationalPoints.map E.ambient.inv
      (rationalPoints.map E.ambient.hom (rationalExtend F K G x)) ∈ _ at he
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using he
  · exact fun hx => d.toHom.map_mem_integralPoints hx

include hOrd d in
/-- Membership of a rational Lie vector in the integral lattice is preserved
and reflected by scalar extension. -/
theorem lie_lattice_iff (y : RationalLie.Space G) :
    E.lie y ∈ RationalLie.lattice B' ↔ y ∈ RationalLie.lattice B := by
  change Lie.targetMapLinear E.ambient.hom K
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G y.toMul)) ∈ RationalLie.lattice B' ↔ _
  rw [iso_lattice d]
  exact B.baseChangeMap_mem_lieLattice_iff ↥𝒪[K] K (fun x => (intersection hOrd x).mp)
    ((GenericLie.equiv ↥𝒪[F] G).symm y)

end LeviExtension

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The weighted unit is unchanged on extended cosets when the chosen
Lie representative is extended with the model and the torus coordinates agree. -/
theorem TorusAlignment.weightedUnit_extend {E : LeviExtension C.i C'.i} (A : TorusAlignment C C' E)
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)
    (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (d : (C.B.baseChange ↥𝒪[K] K).Iso C'.B E.ambient)
    (a : RegularParameter π ρ S) (a' : RegularParameter π' ρ S)
    (c : LeviClasses (U.y a)) (c' : LeviClasses (U'.y a'))
    (hp : E.lie ((U.family.data a).point c) = (U'.family.data a').point c')
    (g : rationalPoints C.G) :
    (U'.family.data a').weightedUnit c' (Quotient.mk _ (E.point g)) =
      (U.family.data a).weightedUnit c (Quotient.mk _ g) := by
  apply A.weightedUnit_eq U U' hOrd (fun x => (E.point_integral_iff hOrd d x).mpr) a a' c c' g
  rw [← hp, ← map_inv, ← E.lie_smul]
  exact E.lie_lattice_iff hOrd d _

end Langlands.Endoscopy.Weighted
