import Langlands.Endoscopy.Weighted.FacetAdjointRigidity
import Langlands.Endoscopy.Weighted.FacetOriginKernelPower
import Langlands.Galois.Local.SeparableHenselian

/-! # Comparing conjugated Galois actions on integral sections by reduction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
    {S : SplitChart R k} (M : C.OriginModel S)

local notation "K" => SeparableClosure F

/-- Smoothness gives lifts of all geometric points of the split special fibre. -/
theorem reduce_surjective : Function.Surjective M.reduce := by
  let : HenselianLocalRing (sepClosureIntegers F) := sepClosed_henselian _
  exact M.special.surjective.comp (M.model.reduction_surjective M.smooth)

variable (σ : Gal(SeparableClosure F/F)) (a : GeometricLie.Points (SeparableClosure F) C.G)

/-- The generic image of `y` is the Galois translate of the generic image
of `x`, conjugated by `a`. -/
def IsGaloisImage (x y : M.model.integralSections) : Prop :=
  (sectionsEquiv C.G).symm (M.model.integralPointMap y) =
    a * (σ • (sectionsEquiv C.G).symm (M.model.integralPointMap x)) * a⁻¹

theorem isGaloisImage_iff (x y : M.model.integralSections) :
    M.IsGaloisImage σ a x y ↔
      galoisConjSections C.G σ a (M.model.integralPointMap x) = M.model.integralPointMap y := by
  unfold IsGaloisImage
  rw [eq_comm]
  exact (sectionsEquiv C.G).toEquiv.eq_symm_apply

/-- Restriction of conjugated Galois translation to integral sections when
it preserves integrality. -/
def integralGalois (hstable : ∀ x, ∃ y, M.IsGaloisImage σ a x y) :
    M.model.integralSections →* M.model.integralSections := by
  let f := fun x => (hstable x).choose
  have hf (x) : M.model.integralPointMap (f x) =
      galoisConjSections C.G σ a (M.model.integralPointMap x) :=
    ((M.isGaloisImage_iff σ a x _).mp (hstable x).choose_spec).symm
  refine ⟨⟨f, M.model.integralPointMap_injective ?_⟩, fun x y => M.model.integralPointMap_injective ?_⟩
  · rw [hf, map_one, map_one]
  · rw [hf, map_mul, map_mul, map_mul, hf, hf]

variable (hstable : ∀ x, ∃ y, M.IsGaloisImage σ a x y)

include hstable in
theorem integralGalois_eq (x y : M.model.integralSections) (hy : M.IsGaloisImage σ a x y) :
    M.integralGalois σ a hstable x = y := by
  apply M.model.integralPointMap_injective
  exact ((M.isGaloisImage_iff σ a x _).mp (hstable x).choose_spec).symm.trans
    ((M.isGaloisImage_iff σ a x _).mp hy)

variable (Φ : GeometricLie.Points (AlgebraicClosure k) S.G →* GeometricLie.Points (AlgebraicClosure k) S.G)
    (had : ∀ x y, M.IsGaloisImage σ a x y →
      GroupScheme.adjoint S.G (AlgebraicClosure k) (M.reduce y) = GroupScheme.adjoint S.G (AlgebraicClosure k) (Φ (M.reduce x)))
    (ht : ∀ t, ∃ x y, M.IsGaloisImage σ a x y ∧ M.reduce x = S.point t ∧
      M.reduce y = Φ (S.point t))

include hstable had ht in
/-- Agreement of the two actions after the adjoint representation and on
lifts of torus points implies agreement on every integral section. -/
theorem reduce_of_isGaloisImage (x y : M.model.integralSections)
    (hy : M.IsGaloisImage σ a x y) : M.reduce y = Φ (M.reduce x) := by
  let f := M.reduce.comp (M.integralGalois σ a hstable)
  have hker : M.reduce.ker ≤ f.ker := by
    intro z hz
    change M.reduce z = 1 at hz
    have hz' : M.IsGaloisImage σ a z (M.integralGalois σ a hstable z) := (hstable z).choose_spec
    obtain ⟨n, hn⟩ := M.reduce_pow_eq_one_of_conj_galois σ a _ _ hz' hz
    apply S.eq_one_of_adjoint_of_pow _ _ n hn
    rw [had _ _ hz', hz, map_one, map_one]
  let ψ := M.reduce.liftOfSurjective M.reduce_surjective ⟨f, hker⟩
  have hψ (z w) (hw : M.IsGaloisImage σ a z w) : ψ (M.reduce z) = M.reduce w := by
    have he : ψ (M.reduce z) = f z := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    rw [he, show f z = M.reduce (M.integralGalois σ a hstable z) from rfl,
      M.integralGalois_eq σ a hstable z w hw]
  have he : ψ = Φ := by
    apply S.hom_ext_of_adjoint
    · intro z
      obtain ⟨u, rfl⟩ := M.reduce_surjective z
      obtain ⟨v, hv⟩ := hstable u
      rw [hψ u v hv, had u v hv]
    · intro t
      obtain ⟨u, v, hv, hu, hv'⟩ := ht t
      exact (congrArg ψ hu.symm).trans ((hψ u v hv).trans hv')
  rw [← he, hψ x y hy]


private theorem smul_geometricPoint (g : rationalPoints C.G) :
    σ • geometricPoint C.G g = geometricPoint C.G g := by
  change Lie.affineMap C.G σ.toAlgHom (Lie.affineMap C.G (Algebra.ofId F K) _) =
    Lie.affineMap C.G (Algebra.ofId F K) _
  rw [← Lie.affineMap_comp, show σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K from
    Subsingleton.elim _ _]

include hstable had ht in
/-- A comparison with the Galois action conjugated by the torus shift
implies fixedness of the reductions of all points of the fixer. -/
theorem fixerReduction_fixed_of_isGaloisImage {v : ToralPoint D ℚ}
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (hle : C.fixer v ≤ M.integral h) (ha : a = C.point h * (σ • C.point h)⁻¹)
    (g : C.fixer v) : Φ (M.fixerReduction h hle g) = M.fixerReduction h hle g := by
  let y := (conjugate (C.point h)).subgroupComap M.model.integralPoints (Subgroup.inclusion hle g)
  let x := (MonoidHom.ofInjective M.model.integralPointMap_injective).symm y
  have hx : (sectionsEquiv C.G).symm (M.model.integralPointMap x) =
      C.point h * geometricPoint C.G g.val * (C.point h)⁻¹ := by
    unfold x
    rw [MonoidHom.apply_ofInjective_symm]
    exact (sectionsEquiv C.G).symm_apply_apply _
  suffices he : M.IsGaloisImage σ a x x from
    (M.reduce_of_isGaloisImage σ a hstable Φ had ht x x he).symm
  unfold IsGaloisImage
  rw [hx, ha, smul_mul', smul_mul', smul_inv', smul_geometricPoint σ g.val]
  group

end Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel
