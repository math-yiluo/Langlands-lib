import Langlands.Stabilization.Elliptic.StableClassRationalSteps
import Langlands.Stabilization.Elliptic.StronglyRegularStableClassRationalProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.BaseChangeReflection

/-! # Rationality of a strongly regular Galois-stable class in a Borel-torus coset

`BorelTorusCosetRationalStatement` follows from `StronglyRegularStableClassRationalStatement`:
a rational point `γ₀` in the geometric class of `y = j(t) · d(x)` lies in the coset
`j(t) · D(F)`, because `j(t)⁻¹ γ₀` is a product of a commutator and a conjugate of `d(x)`
over the algebraic closure, and membership in the closed subgroup `D` descends along the
faithfully flat map `Spec F̄ → Spec F`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The rationality of strongly regular Galois-stable classes gives their rationality inside
a coset of the derived group through a rational point of a torus. -/
theorem borelTorusCosetRational_of_stronglyRegular
    (h : StronglyRegularStableClassRationalStatement) : BorelTorusCosetRationalStatement := by
  intro F _ _ G hqs hsc a B i T j _ _ t x y hcent hstable hy
  obtain ⟨γ₀, g, hg⟩ := h hqs hsc a y hcent hstable
  let b := algebraBaseMap F (AlgebraicClosure F)
  let r : Over.mk b ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk b (by simp)
  have hφ : ∀ p : rationalPoints G,
      baseChangeBasePointsEquiv b G (baseChangeSectionHom b G p) = r ≫ p := by
    intro p
    change baseChangeBasePointsEquiv b G ((baseChangeBasePointsEquiv b G).symm (r ≫ p)) = _
    exact MulEquiv.apply_symm_apply _ _
  let d := a.derivedInclusion
  have hd := a.isCover.isDerivedSubgroup
  let γr : rationalPoints G := γ₀
  let jt : rationalPoints G := rationalPoints.map j t
  let p : rationalPoints G := jt⁻¹ * γr
  let J : Over.mk b ⟶ G.X := r ≫ jt
  let X : Over.mk b ⟶ G.X := baseChangeBasePointsEquiv b a.derived x ≫ d.hom.hom
  let g' : Over.mk b ⟶ G.X := baseChangeBasePointsEquiv b G g
  have hy' : baseChangeBasePointsEquiv b G y = J * X := by
    rw [hy, map_mul, hφ]
    congr 1
    exact baseChangeBasePointsEquiv_comp b d x
  have hg' : g' * (J * X) * g'⁻¹ = r ≫ γr := by
    rw [← hy', ← hφ, ← hg]
    simp only [g', map_mul, map_inv]
  have hrp : r ≫ p = (J⁻¹ * g' * J⁻¹⁻¹ * g'⁻¹) * (g' * X * g'⁻¹) := by
    change r ≫ (jt⁻¹ * γr) = _
    rw [MonObj.comp_mul, GrpObj.comp_inv]
    change J⁻¹ * (r ≫ γr) = _
    rw [← hg']
    group
  have hmem : r ≫ p ∈ (SubgroupFunctor.range d).carrier (Over.mk b) := by
    rw [hrp]
    exact ((SubgroupFunctor.range d).carrier _).mul_mem
      (hd.containsCommutators _ J⁻¹ g')
      (hd.isNormal _ g' X trivial (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩))
  have : Mono d.hom.hom := hd.isRepresentedBy.1
  have hfpqc := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Flat b := hfpqc.2.1
  have : Surjective b := hfpqc.1
  have : QuasiCompact b := hfpqc.2.2
  have : EffectiveEpi r.left := by change EffectiveEpi b; infer_instance
  obtain ⟨n, hn⟩ := SubgroupFunctor.mem_range.mp
    (SubgroupFunctor.mem_range_of_comp_mem_range d r hmem)
  refine ⟨n, g, ?_⟩
  rw [hg]
  congr 1
  change γr = jt * (n ≫ d.hom.hom)
  rw [hn]
  simp only [p, mul_inv_cancel_left]

/-- Kottwitz (1982), proof of Theorem 4.1: the translated Steinberg cross-section step. -/
theorem borelTorusCosetRational : BorelTorusCosetRationalStatement :=
  borelTorusCosetRational_of_stronglyRegular stronglyRegularStableClassRational

end Langlands.Stabilization.Elliptic
