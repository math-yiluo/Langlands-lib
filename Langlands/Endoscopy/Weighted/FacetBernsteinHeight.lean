import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Endoscopy.Weighted.FacetBernsteinAction
import Langlands.Endoscopy.Weighted.FacetFaceLeviProof
import Langlands.Endoscopy.Weighted.FacetChamberHeights
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.LeadingHeight

/-! # Heights of the minimal Levi in a larger parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard Plancherel
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

@[simp] theorem realCocharacter_ratMap (l : ToralPoint D ℚ) (χ : D.X) :
    realCocharacter l (ratMap D.X χ) = (l χ : ℝ) := by
  simp [realCocharacter, ratMap]

omit [Finite k] [FiniteDimensional ℝ V] in
theorem Transport.RationalDirection.real_mem_flat {l : ToralPoint D ℚ} (hl : t.RationalDirection l)
    (e : V ≃ₗ[ℝ] RealCocharacters D) : e.symm (realCocharacter l) ∈ t.flat e ∅ := by
  refine ⟨?_, fun τ z => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simp at ha
  · rw [LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a χ => simp [realCocharacter, hl τ χ]
    | add x y hx hy => simp only [map_add, hx, hy]

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

include J in
omit [FiniteDimensional ℝ V] in
/-- Each relative zero root belongs to the Levi of every parabolic in this apartment. -/
theorem minimalRoots_subset : t.minimalRoots ⊆ T := by
  obtain ⟨ψ, w, hw, -, hc⟩ := J.restricts.exists_direction J.Q
  intro a ha
  apply (J.restricts.pairing_eq_zero_iff hw hc ⟨a, ha.1⟩).mp
  let l : ToralPoint D ℚ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ w
  have hl : t.RationalDirection l := fun τ χ =>
    congrArg (fun z : ℤ => (z : ℚ)) (hw.weight_transport Y.realizes τ χ)
  have he : (w (D.datum.root a) : ℚ) = 0 := ha.2 l hl
  exact_mod_cast he

variable {M : Chart t.minimalRoots P} {j : M.G ⟶ Y.C.G}

omit [FiniteDimensional ℝ V] in
theorem minimal_factor (hj : Y.C.Restricts M (fun _ h => h.1) j) :
    ∃ f : M.G ⟶ J.L.G, f ≫ J.l = j ∧ J.L.Restricts M J.minimalRoots_subset f := by
  obtain ⟨ψ, w, hw, -, hc⟩ := J.restricts.exists_direction J.Q
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range J.l := by
    rw [← hc]
    exact hj.le_centralizer hw fun a =>
      (J.restricts.pairing_eq_zero_iff hw hc ⟨a.val, a.property.1⟩).mpr (J.minimalRoots_subset a.property)
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  have : Mono j.hom.hom := hj.closed.mono_overHom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le hle
  exact ⟨f, hf, J.restricts.of_comp hj J.minimalRoots_subset hf⟩

/-- The valuation identity for minimal Levi characters gives precisely the projected
height of the translation in the flat of the larger Levi. -/
theorem heightVector_minimal (hi : t.Invariant e) (hj : Y.C.Restricts M (fun _ h => h.1) j)
    (m : rationalPoints M.G) (l : ToralPoint D ℚ) (hl : t.RationalDirection l)
    (hval : ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ)) :
    J.heightVector (rationalPoints.map j m) = t.flatHeight e T l := by
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  obtain ⟨f, hf, hr⟩ := J.minimal_factor hj
  have h : J.Q.height (rationalPoints.map j m) = valuationHeight J.L.G (rationalPoints.map f m) := by
    have hmap : rationalPoints.map j m = rationalPoints.map J.l (rationalPoints.map f m) := by
      rw [← hf]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hmap]
    simpa only [mul_one, J.Q.height_one, add_zero] using J.Q.height_mul (rationalPoints.map f m) 1
  apply J.height.1
  apply AddMonoidHom.ext
  intro χ
  let v : t.flat e ∅ := ⟨_, hl.real_mem_flat e⟩
  rw [J.eval_heightVector, h, valuationHeight_map, AddMonoidHom.comp_apply, hval, hr.character]
  change _ = J.L.eval t e ((t.flat e T).orthogonalProjectionOnto v.val) χ
  rw [Chart.eval_projection J.L hi J.restricts_transport v χ]
  simp only [v, LinearEquiv.apply_symm_apply, realCocharacter_ratMap]

omit [FiniteDimensional ℝ V] in
/-- The spherical height monomial transforms under the parabolic, is invariant
on the right by the level and equals one on the entire special compact. -/
theorem height_single_transforms {P₀ K : Subgroup (rationalPoints Y.C.G)}
    (hp : P₀ ≤ (rationalPoints.map J.Q.p).range) (hk : K ≤ Y.base.model.integralPoints) :
    let χ := fun g => AddMonoidAlgebra.single (J.heightVector g) (1 : ℝ)
    Bernstein.Transforms P₀ K χ χ ∧ ∀ g ∈ Y.base.model.integralPoints, χ g = 1 := by
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have he (g : rationalPoints Y.C.G) (k : rationalPoints Y.C.G) (h : k ∈ Y.base.model.integralPoints) :
      J.heightVector (g * k) = J.heightVector g := by
    unfold heightVector
    rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ h]
  have h1 : J.heightVector 1 = 0 := by
    unfold heightVector
    rw [J.Q.height_one, map_zero]
  dsimp only
  refine ⟨⟨fun g z hz => by simp only [he g z (hk hz)], ?_⟩, ?_⟩
  · intro p h g
    obtain ⟨y, rfl⟩ := hp h
    simp only [J.heightVector_map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  · intro g hg
    have h := he 1 g hg
    rw [one_mul, h1] at h
    rw [h]
    rfl

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
