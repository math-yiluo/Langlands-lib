import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.Endoscopy.Weighted.TameRootNonzero
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights

/-! # Translating split bounds by a rational cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {l : ToralPoint D ℚ} {g : rationalPoints C.G}

local notation "Ω" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "ord" => LocalField.algebraicExtensionAddValuation F Ω

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem section_map {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (z : rationalPoints G) :
    AffineWeil.sectionsCoeffEquiv F H (rationalPoints.map f z) =
      AffineWeil.sectionsCoeffEquiv F G z ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [rationalPoints.map_apply, AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

/-- Evaluating the cocharacter at a uniformizer moves the split bounds
by the negative of its integral weight on each root. -/
theorem InApartment.exists_translation {ν : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hν : C.InApartment ν w)
    (hl : ∀ a : R, l (D.datum.root a) = -(w (D.datum.root a) : ℚ)) :
    ∃ g : (Dynamic.parabolic ν).rationalPoints,
      ∀ (v : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel C.G Ω)),
        C.splitBound (v + l) d (C.geometricAdjoint g.val X) ↔ C.splitBound v d X := by
  let π : Fˣ := Units.mk0 A.uniformizer A.uniformizer_ne_zero
  let x := (Gm.algebraPointsEquiv (R := CommRingCat.of F) F).symm π
  let u := (AffineWeil.sectionsCoeffEquiv F (GmF).toGrp).symm x
  let g := rationalPoints.map ν u
  have hg : g ∈ (Dynamic.parabolic ν).rationalPoints := by
    apply Dynamic.centralizer_le_parabolic
    apply Dynamic.range_le_centralizer
    exact SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩
  let y := Lie.affineMap (GmF).toGrp (Algebra.ofId F Ω) x
  have he : Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G g) =
      y ≫ ν.hom.hom := by
    have e : AffineWeil.sectionsCoeffEquiv F C.G g =
        AffineWeil.sectionsCoeffEquiv F (GmF).toGrp u ≫ ν.hom.hom :=
      section_map ν u
    rw [e, show AffineWeil.sectionsCoeffEquiv F (GmF).toGrp u = x from MulEquiv.apply_symm_apply _ _]
    dsimp only [y]
    rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  obtain ⟨h, hh, hχ⟩ := hν y
  have hy : Gm.algebraPointsEquiv (R := CommRingCat.of F) Ω y =
      Units.map (Algebra.ofId F Ω).toMonoidHom π := by
    dsimp only [y, x]
    rw [← Gm.algebraPointsEquiv_symm_naturality, MulEquiv.apply_symm_apply]
  have hv (a : R) : ord (Lie.characterValue (C.L.weight (D.datum.root a)) h : Ω) =
      (((w (D.datum.root a) : ℤ) : ℝ) : WithTop ℝ) := by
    rw [hχ, SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    change ord ((Gm.algebraPointsEquiv (R := CommRingCat.of F) Ω y ^ w (D.datum.root a) : Ωˣ) : Ω) = _
    rw [hy, Units.val_zpow_eq_zpow_val]
    change ord ((algebraMap F Ω A.uniformizer) ^ w (D.datum.root a)) = _
    rw [addValuation_zpow A.addValuation_uniformizer, mul_one]
  refine ⟨⟨g, hg⟩, fun v d X => ?_⟩
  change C.splitBound _ _ (adjoint C.G Ω (Lie.affineMap C.G (Algebra.ofId F Ω)
    (AffineWeil.sectionsCoeffEquiv F C.G g)) X) ↔ _
  rw [he, hh]
  obtain ⟨⟨H,z⟩, rfl⟩ := C.expand.surjective X
  rw [C.adjoint_point_expand, splitBound, splitBound, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  have hd : rootDepth (v + l) d a = rootDepth v d a + (w (D.datum.root a) : ℚ) := by
    rw [rootDepth, rootDepth, LinearMap.add_apply, hl]
    ring
  change _ ≤ ord ((Lie.characterValue (C.L.weight (D.datum.root a)) h : Ω) * z a) ↔ _
  rw [hd, Rat.cast_add, Rat.cast_intCast, WithTop.coe_add, AddValuation.map_mul, hv,
    add_comm _ (ord (z a))]
  exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

/-- Transport of geometric split bounds gives conjugacy of the full fixers.
Conjugation preserves the height-zero condition regardless of the height of `g`. -/
theorem map_fixer_of_translation
    (hg : ∀ (v : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel C.G Ω)),
      C.splitBound (v + l) d (C.geometricAdjoint g X) ↔ C.splitBound v d X)
    (v : ToralPoint D ℚ) :
    (C.fixer v).map (MulAut.conj g).toMonoidHom = C.fixer (v + l) := by
  ext x
  obtain ⟨a, rfl⟩ := (MulAut.conj g).surjective x
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, MulAut.conj_apply, mem_fixer,
    mem_fixer, fixes_iff, fixes_iff, valuationHeight_mul, valuationHeight_mul, valuationHeight_inv]
  have eh : valuationHeight C.G g + valuationHeight C.G a + -valuationHeight C.G g =
      valuationHeight C.G a := by abel
  rw [eh]
  refine and_congr Iff.rfl (forall_congr' fun d => ?_)
  have hsur : Function.Surjective (C.geometricAdjoint g) := by
    intro Y
    refine ⟨C.geometricAdjoint g⁻¹ Y, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hsur.forall (p := fun X =>
    C.splitBound (v + l) d (C.geometricAdjoint (g * a * g⁻¹) X) ↔ C.splitBound (v + l) d X)]
  refine forall_congr' fun X => ?_
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply,
    hg, hg]

end Langlands.Endoscopy.Weighted.Facet.Chart
