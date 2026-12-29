import Langlands.Endoscopy.Tempered.DiagramDilationStatement
import Langlands.Endoscopy.Tempered.OrdinaryDilationProof
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # Dilation of charts and ordinary diagrams -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

namespace KernelRows
variable {F : Type} [Field F] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    {K : Type} [Field K] [Algebra F K]

attribute [local instance] TorusExistence.isAffineHom_baseChange

private theorem centralizer_le (x : Space G) (a : F) :
    Lie.elementCentralizer G x.toMul ≤ Lie.elementCentralizer G (a • x).toMul := by
  intro U g hg A _ _ u
  have h := (Lie.mem_elementCentralizer_adjoint_iff G x.toMul (u ≫ g)).mp
    ((Lie.elementCentralizer G x.toMul).comp_mem u hg)
  have hh : u ≫ g ∈ (Lie.elementCentralizer G (a • x).toMul).carrier _ := by
    apply (Lie.mem_elementCentralizer_adjoint_iff G _ _).mpr
    change adjoint G A (u ≫ g) (lieKernelMapLinear G (Algebra.ofId F A) (a • x)) =
      lieKernelMapLinear G (Algebra.ofId F A) (a • x)
    rw [map_smulₛₗ, map_smul]
    exact congrArg (fun w => algebraMap F A a • w) h
  simpa only [Category.id_comp] using (Lie.mem_elementCentralizer G).mp hh A (𝟙 _)

/-- Scaling a tangent point by a unit leaves the subgroup functor unchanged
on all test schemes. -/
theorem centralizer_dilate (x : Space G) (a : Fˣ) :
    Lie.elementCentralizer G (a • x).toMul = Lie.elementCentralizer G x.toMul := by
  refine le_antisymm ?_ (centralizer_le x (a : F))
  have h : Lie.elementCentralizer G (a • x).toMul ≤
      Lie.elementCentralizer G (a⁻¹ • a • x).toMul := centralizer_le (a • x) ((a⁻¹ : Fˣ) : F)
  rwa [inv_smul_smul] at h

private theorem character_scale {T : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom T.toGrp.X.hom] (χ : characterLattice T) (v : Space T.toGrp) (b : K) :
    (Lie.characterValue χ (b • v).toMul.val : DualNumber K).snd =
      b * (Lie.characterValue χ v.toMul.val : DualNumber K).snd := by
  rw [lieKernel_smul_toMul, lieKernelScale_val, CocharacterDatum.characterValue_affineMap]
  exact GeneralLinear.DualNumber.epsilonScale_snd b (Lie.characterValue χ v.toMul.val)

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Reuse the geometric conjugator and the pinned torus isomorphism. -/
theorem rows_dilate {y : Space H} (hy : y ∈ C.Rows) (a : Fˣ) : a • y ∈ C.Rows := by
  obtain ⟨g, v, f, hf, hg, hr⟩ := hy
  have := C.pinH.toSplitPinning.isSplitTorus.isAffineHom
  have := C.pinS.toSplitPinning.isSplitTorus.isAffineHom
  let b := algebraMap F K (a : F)
  let u := Additive.ofMul v
  refine ⟨g, (b • u).toMul, f, hf, ?_, ?_⟩
  · change adjoint H K g (lieKernelMapLinear H (Algebra.ofId F K) ((a : F) • y)) =
      Lie.kernelBaseChangeLinearEquiv F K H K
        (Lie.targetMapLinear C.pinH.toSplitPinning.inclusion K (b • u))
    rw [map_smulₛₗ, map_smul, map_smul, map_smul]
    exact congrArg (fun w => b • w) hg
  · intro i
    let α := C.pinS.toSplitPinning.rootDatum.root i
    let L := Lie.targetMapLinear (CommGroupScheme.groupHom f.hom) K
    change (Lie.characterValue α (L (b • u)).toMul.val : DualNumber K).snd ≠ 0
    rw [map_smul, character_scale]
    exact mul_ne_zero ((map_ne_zero (algebraMap F K)).mpr a.ne_zero) (hr i)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem regular_dilate {x : Space G} (hx : Regular G x) (a : Fˣ) : Regular G (a ^ 2 • x) := by
  obtain ⟨hn, T, i, hi, hc⟩ := hx
  refine ⟨?_, T, i, hi, ?_⟩
  · intro he
    have h := discriminant_dilate a⁻¹ (a ^ 2 • x)
    rw [inv_pow, inv_smul_smul, lieDiscriminantFactor, lieDiscriminantFactor, he,
      map_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero] at h
    exact (Real.sqrt_pos.mpr (AbsoluteValue.pos _ hn)).ne' (Complex.ofReal_eq_zero.mp h)
  · rw [centralizer_dilate]
    exact hc

/-- Transport a chart with its torus and embedding fixed. -/
def scaleChart {x : Space G} (X : RegularChart x) (a : Fˣ) : RegularChart (a ^ 2 • x) :=
  letI : IsAffineHom X.T.toGrp.X.hom := X.maximal.2.1.isAffineHom
  { T := X.T
    i := X.i
    maximal := X.maximal
    represents := by rw [centralizer_dilate]; exact X.represents
    regular := regular_dilate X.regular a
    t := (((a ^ 2 : Fˣ) : F) • Additive.ofMul X.t).toMul
    point := by
      apply Additive.ofMul.injective
      change Lie.targetMapLinear X.i F (((a ^ 2 : Fˣ) : F) • Additive.ofMul X.t) =
        ((a ^ 2 : Fˣ) : F) • x
      rw [map_smul]
      exact congrArg (fun w : Space G => ((a ^ 2 : Fˣ) : F) • w) (congrArg Additive.ofMul X.point) }

private theorem chart_point {x : Space G} {z : Space S} (X : RegularChart x) (Z : RegularChart z)
    (f : X.T ≅ Z.T) (hf : Lie.targetMap (CommGroupScheme.groupHom f.hom) F X.t = Z.t) (a : Fˣ) :
    Lie.targetMap (CommGroupScheme.groupHom f.hom) F (scaleChart X a).t = (scaleChart Z a).t := by
  have := X.maximal.2.1.isAffineHom
  have := Z.maximal.2.1.isAffineHom
  apply Additive.ofMul.injective
  let b := ((a ^ 2 : Fˣ) : F)
  change Lie.targetMapLinear (CommGroupScheme.groupHom f.hom) F (b • Additive.ofMul X.t) =
    b • Additive.ofMul Z.t
  rw [map_smul]
  exact congrArg (fun w : Space Z.T.toGrp => b • w) (congrArg Additive.ofMul hf)

/-- The new diagram uses the same admissible embedding and inner lift. -/
def scaleDiagram {y : Space H} {x : Space G} (d : C.Diagram y x) (a : Fˣ) :
    C.Diagram (a ^ 2 • y) (a ^ 2 • x) where
  X := scaleChart d.X a
  z := a ^ 2 • d.z
  target := ⟨scaleChart d.target.Y a, scaleChart d.target.Z a, d.target.a, d.target.admissible,
    chart_point _ _ _ d.target.point a⟩
  b := d.b
  lift := d.lift
  inner := d.inner
  point := chart_point _ _ _ d.point a

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem root_scale {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] (α : splitCharacters F K T) (v : Space T.toGrp) (c : F) :
    let L := Lie.kernelBaseChangeLinearEquiv F K T.toGrp K
    let E := lieKernelMapLinear T.toGrp (Algebra.ofId F K)
    (Lie.characterValue α (L.symm (E (c • v))).toMul.val : DualNumber K).snd =
      algebraMap F K c * (Lie.characterValue α (L.symm (E v)).toMul.val : DualNumber K).snd := by
  dsimp only
  rw [map_smulₛₗ, map_smul]
  exact character_scale α _ _

/-- All the canonical Lie `a`-data scale by the same rational square. -/
theorem rootValue_dilate {y : Space H} {x : Space G} (d : C.Diagram y x) (a : Fˣ)
    (α : splitCharacters F K d.target.Z.T) :
    (scaleDiagram d a).rootValue α = algebraMap F K (a : F) ^ 2 * d.rootValue α := by
  have := d.target.Z.maximal.2.1.isAffineHom
  rw [← map_pow, ← Units.val_pow_eq_pow_val]
  exact root_scale α (Additive.ofMul d.target.Z.t) _

end KernelRows
open KernelRows

set_option maxHeartbeats 800000 in
theorem diagramDilation : DiagramDilationStatement := by
  intro F _ _ _ _ K _ _ _ G S H _ _ _ _ _ _ C D h
  have row (y : Space H) (a : Fˣ) : a ^ 2 • y ∈ D.rows ↔ y ∈ D.rows := by
    rw [h.1]
    exact ⟨fun hy => by
      have he := rows_dilate (C := C) (y := a ^ 2 • y) hy ((a ^ 2)⁻¹)
      rwa [inv_smul_smul] at he, fun hy => rows_dilate (C := C) (y := y) hy (a ^ 2)⟩
  have image (y : Space H) (x : Space G) (a : Fˣ) :
      D.image (a ^ 2 • y) (a ^ 2 • x) ↔ D.image y x := by
    rw [h.2.1, h.2.1]
    constructor
    · rintro ⟨d⟩
      simpa only [inv_pow, inv_smul_smul] using Nonempty.intro (scaleDiagram d a⁻¹)
    · exact fun ⟨d⟩ => ⟨scaleDiagram d a⟩
  refine ⟨row, image, ?_⟩
  constructor
  · intro hom y hy x d a
    rw [(hom y (h.1.symm ▸ hy) a).2 x]
    exact div_self ((D.support y x).mpr ((h.2.1 y x).mpr ⟨d⟩))
  · intro ratio y hy a
    refine ⟨(row y a).mpr hy, fun x => ?_⟩
    by_cases hm : D.image y x
    · obtain ⟨d⟩ := (h.2.1 y x).mp hm
      exact (div_eq_one_iff_eq ((D.support y x).mpr hm)).mp (ratio y (h.1 ▸ hy) x d a)
    · have hx := not_congr (D.support y x)
      have hz := not_congr ((D.support _ _).trans (image y x a))
      exact (not_ne_iff.mp (hz.mpr hm)).trans (not_ne_iff.mp (hx.mpr hm)).symm

end Langlands.Endoscopy.Tempered
