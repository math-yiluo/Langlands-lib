import Langlands.Endoscopy.Weighted.FacetJumpProjection
import Langlands.Endoscopy.Weighted.FacetKPApartmentWeights
import Langlands.Endoscopy.Weighted.FacetAdjointLattice
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetHeightLawInputs

/-! # Grade actions under a translation along an apartment cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {v l : ToralPoint D ℚ} {w : D.X →ₗ[ℤ] ℤ}

local notation "K" => SeparableClosure F
local notation "base" => Spec (CommRingCat.of F)
local notation "GmF" => GroupScheme.Gm base
local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)

variable {n : ℕ} (c : Lie.FiniteCoordinates C.G n)

namespace InApartment

/-- Projecting onto weight `j` commutes with moving depth by `s * j`
when the apartment position moves by `s` times the cocharacter. -/
theorem part_mem_shift {ν : (GmF).toGrp ⟶ C.G} (hw : C.InApartment ν w) (hl : ∀ χ, l χ = (w χ : ℚ))
    (f : C.Coordinates) (v : ToralPoint D ℚ) (d s : ℚ) (j : ℤ) (X : RationalLie.Space C.G) :
    c.weightPart F ν j X ∈ f.lattice (v + s • l) (d + s * j) ↔
      c.weightPart F ν j X ∈ f.lattice v d := by
  rw [← f.splitBound_iff, ← f.splitBound_iff]
  change C.splitBound _ _ (extLie (c.weightPart F ν j X)) ↔
    C.splitBound _ _ (extLie (c.weightPart F ν j X))
  rw [← c.weightPart_lieKernelMapLinear_base K ν j X]
  unfold splitBound
  rw [hw.weightPart_coords c j X]
  apply and_congr
  · by_cases hj : j = 0 <;> simp [hj]
  · refine forall_congr' fun a => ?_
    by_cases hj : j = w (D.datum.root a)
    · have he : rootDepth (v + s • l) (d + s * j) a = rootDepth v d a := by
        rw [rootDepth, rootDepth, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hl, hj]
        ring
      rw [he]
    · simp [Ne.symm hj]

theorem part_mem {ν : (GmF).toGrp ⟶ C.G} (hw : C.InApartment ν w) (f : C.Coordinates) {d : ℚ}
    {X : RationalLie.Space C.G} (hX : X ∈ f.lattice v d) (j : ℤ) :
    c.weightPart F ν j X ∈ f.lattice v d := by
  rw [← f.splitBound_iff]
  change C.splitBound v d (extLie (c.weightPart F ν j X))
  rw [← c.weightPart_lieKernelMapLinear_base K ν]
  exact hw.splitBound_weightPart_ext c j ((f.splitBound_iff _ _ _).mpr hX)

/-- In an off-diagonal block one of the two fixed positions improves the
depth by a strictly positive amount. -/
theorem part_strict {ν : (GmF).toGrp ⟶ C.G} (hw : C.InApartment ν w) (hl : ∀ χ, l χ = (w χ : ℚ))
    (f : C.Coordinates) {d s : ℚ} (hs : 0 < s) {g : rationalPoints C.G}
    (hp : g ∈ C.fixer (v + s • l)) (hm : g ∈ C.fixer (v - l))
    {X : RationalLie.Space C.G} (hX : X ∈ f.lattice v d) {i j : ℤ} (hne : i ≠ j) :
    c.weightPart F ν i (g • c.weightPart F ν j X) ∈ f.strict v d := by
  have step (a : ℚ) (hg : g ∈ C.fixer (v + a • l)) (ha : 0 < a * (j - (i : ℚ))) :
      c.weightPart F ν i (g • c.weightPart F ν j X) ∈ f.strict v d := by
    have hY := (hw.part_mem_shift c hl f v d a j X).mpr (hw.part_mem c f hX j)
    have hZ := hw.part_mem c f (f.smul_mem_lattice hg hY) i
    apply f.lattice_add_le_strict ha
    apply (hw.part_mem_shift c hl f v _ a i _).mp
    rw [show d + a * (j - (i : ℚ)) + a * i = d + a * j by ring]
    exact hZ
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact step s hp (mul_pos hs (sub_pos.mpr (by exact_mod_cast hij)))
  · exact step (-1) (by simpa [sub_eq_add_neg] using hm)
      (mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr (by exact_mod_cast hji)))

private theorem part_scalar (ν : (GmF).toGrp ⟶ C.G) (s : rationalPoints (GmF).toGrp)
    (j : ℤ) : ∃ a : F, ∀ X : RationalLie.Space C.G,
      c.weightPart F ν j (rationalPoints.map ν s • X) = a • c.weightPart F ν j X ∧
      rationalPoints.map ν s • c.weightPart F ν j X = a • c.weightPart F ν j X := by
  let u := AffineWeil.sectionsCoeffEquiv F (GmF).toGrp s
  let b (m : ℤ) : F := Lie.characterValue (Gm.powerHom base m) u
  let x := rationalPoints.map ν s
  refine ⟨b j, fun X => ?_⟩
  have ht : X ∈ ⨆ m : ℤ, weightSpace ν (Gm.powerHom base m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Y =>
    c.weightPart F ν j (x • Y) = b j • c.weightPart F ν j Y ∧
      x • c.weightPart F ν j Y = b j • c.weightPart F ν j Y) ht ?_ ?_ ?_
  · intro m Y hY
    have he : x • Y = b m • Y := by
      have hz := mem_weightSpace.mp hY F u
      have hid : lieKernelMapLinear C.G (Algebra.ofId F F) Y = Y :=
        congrArg Additive.ofMul (lieKernelMap_id C.G Y.toMul)
      rw [hid] at hz
      change GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map ν s)) Y = _
      rw [AffineWeil.sectionsCoeffEquiv_target]
      exact hz
    rw [he, map_smul, c.weightPart_of_mem_powerWeight ν hY]
    by_cases hj : j = m
    · subst m
      simp only [ite_true, he, and_self]
    · simp [hj, rationalAdjoint_zero]
  · simp [rationalAdjoint_zero]
  · rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only [rationalAdjoint_add, map_add, ha, ha', hb, hb', smul_add, and_self]

/-- Conjugating by the cocharacter leaves the diagonal blocks unchanged. -/
private theorem part_conjugate (ν : (GmF).toGrp ⟶ C.G) (s : rationalPoints (GmF).toGrp)
    (g : rationalPoints C.G) (j : ℤ) (X : RationalLie.Space C.G) :
    let x := rationalPoints.map ν s
    c.weightPart F ν j ((x * g * x⁻¹) • c.weightPart F ν j X) =
      c.weightPart F ν j (g • c.weightPart F ν j X) := by
  let x := rationalPoints.map ν s
  obtain ⟨a, ha⟩ := part_scalar c ν s j
  have hsc : ∀ Y : RationalLie.Space C.G, x • c.weightPart F ν j Y = a • c.weightPart F ν j Y :=
    fun Y => (ha Y).2
  let Y := x⁻¹ • X
  have hY : x • Y = X := smul_inv_smul x X
  rw [← hY, (ha Y).1, ← hsc Y]
  dsimp only
  rw [mul_smul, inv_smul_smul, mul_smul, (ha _).1, hsc Y]
  have hsmul : g • (a • c.weightPart F ν j Y) = a • (g • c.weightPart F ν j Y) :=
    map_smul (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) a _
  rw [hsmul, map_smul (c.weightPart F ν j) a]

/-- If an element and its conjugate both fix positions on the two sides,
their actions on the depth lattice differ by a map to the strict lattice. -/
theorem difference_strict {ν : (GmF).toGrp ⟶ C.G} (hw : C.InApartment ν w) (hl : ∀ χ, l χ = (w χ : ℚ))
    (f : C.Coordinates) (s : rationalPoints (GmF).toGrp)
    {d ε : ℚ} (hε : 0 < ε) {g g' : rationalPoints C.G}
    (he : g' = rationalPoints.map ν s * g * (rationalPoints.map ν s)⁻¹)
    (hp : g ∈ C.fixer (v + ε • l)) (hm : g ∈ C.fixer (v - l))
    (hp' : g' ∈ C.fixer (v + ε • l)) (hm' : g' ∈ C.fixer (v - l))
    {X : RationalLie.Space C.G} (hX : X ∈ f.lattice v d) :
    g' • X - g • X ∈ f.strict v d := by
  let c := Lie.finiteCoordinates C.G
  let π := c.weightPart F ν
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∑ j ∈ S, π j = 1 :=
    ⟨_, c.sum_weightPart F ν⟩
  have hsum (Y : RationalLie.Space C.G) : ∑ j ∈ S, π j Y = Y := by
    rw [← LinearMap.sum_apply, hS, Module.End.one_apply]
  have hadd (a : rationalPoints C.G) :
      a • X = ∑ j ∈ S, a • π j X := by
    conv_lhs => rw [← hsum X]
    exact map_sum (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G a)) _ _
  rw [hadd g', hadd g, ← Finset.sum_sub_distrib]
  refine (f.strict v d).sum_mem fun j _ => ?_
  rw [← hsum (g' • π j X), ← hsum (g • π j X), ← Finset.sum_sub_distrib]
  refine (f.strict v d).sum_mem fun i _ => ?_
  by_cases hij : i = j
  · subst i
    have heq : π j (g' • π j X) = π j (g • π j X) := by
      rw [he]
      exact part_conjugate c ν s g j X
    rw [heq, sub_self]
    exact (f.strict v d).zero_mem
  · exact (f.strict v d).sub_mem (hw.part_strict c hl f hε hp' hm' hX hij)
      (hw.part_strict c hl f hε hp hm hX hij)

/-- Successive conjugates with the indicated fixed positions have the
same action on every grade at `v`. -/
theorem conjugate_mem_gradeKernel {ν : (GmF).toGrp ⟶ C.G} (hw : C.InApartment ν w) (hl : ∀ χ, l χ = (w χ : ℚ))
    (f : C.Coordinates) (hr : ∀ d, (f.leading v d).range = t.grade v d)
    (s : rationalPoints (GmF).toGrp) {ε : ℚ} (hε : 0 < ε) {g g' : rationalPoints C.G}
    (he : g' = rationalPoints.map ν s * g * (rationalPoints.map ν s)⁻¹)
    (h : g ∈ C.fixer v) (hp : g ∈ C.fixer (v + ε • l)) (hm : g ∈ C.fixer (v - l))
    (h' : g' ∈ C.fixer v) (hp' : g' ∈ C.fixer (v + ε • l)) (hm' : g' ∈ C.fixer (v - l)) :
    g' * g⁻¹ ∈ f.gradeKernel hr := by
  change g' * g⁻¹ ∈ ((f.gradePerm hr).ker.map (C.fixer v).subtype : Set (rationalPoints C.G))
  rw [f.gradePerm_ker_eq hr]
  refine ⟨(C.mem_fixer _ _).mp ((C.fixer v).mul_mem h' ((C.fixer v).inv_mem h)), ?_⟩
  intro d X Y hY
  rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff]
  have hX := f.smul_mem_lattice ((C.fixer v).inv_mem h) X.property
  have hdiff := hw.difference_strict hl f s hε he hp hm hp' hm' hX
  rw [smul_inv_smul] at hdiff
  change Y.val - X.val ∈ _
  rw [hY, mul_smul]
  exact hdiff

end InApartment
end Langlands.Endoscopy.Weighted.Facet.Chart
