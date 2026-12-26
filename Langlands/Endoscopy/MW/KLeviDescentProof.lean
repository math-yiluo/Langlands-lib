import Langlands.Endoscopy.MW.KLeviDescent
import Langlands.Endoscopy.MW.KLeviCoordsProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Projected Levi cocycles from corrected frame maps -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace KLeviSpace
variable {K : KSpace} {L : KLeviSpace K} {i j k : L.support}

private theorem inclusion_action (x y : L.Geo i) :
    L.incl i (x * y * (x ≫ (L.part i).origin.actM.hom.hom.hom)⁻¹) =
      (x ≫ (L.part i).m.hom.hom) * L.incl i y *
        ((x ≫ (L.part i).m.hom.hom) ≫ (K.θ i.val).hom.hom.hom)⁻¹ := by
  have h := ((parabolicSpaces (L.part i).toParabolicPair (K.θ i.val)).2.2.1
    (L.part i).origin).2.2.2 (barSpec ℝ) x y x⁻¹
  simp only [GrpObj.inv_comp] at h
  exact h

private theorem inclusion_pull (a : barSpec ℝ ⟶ barSpec ℝ) (x : L.Geo i) :
    L.incl i (a ≫ x) = a ≫ L.incl i x :=
  ((parabolicSpaces (L.part i).toParabolicPair (K.θ i.val)).2.2.1 (L.part i).origin).2.2.1 a x

namespace Comparison
variable (C D : L.Comparison i j)

private theorem belongs (b : barSpec ℝ ⟶ barSpec ℝ) (z : K.GeomPoints i.val)
    (h : ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (y : T ⟶ (K.family.component j.val).G.X),
      K.adjusted i.val j.val D.g a y =
        (a ≫ z) * K.adjusted i.val j.val C.g (a ≫ b) y * (a ≫ z)⁻¹) :
    ∃ m : L.Geo i, m ≫ (L.part i).m.hom.hom = z := by
  apply SubgroupFunctor.mem_range.mp
  apply ((L.part i).toParabolicPair.joint_iff z).mp
  have aux (F : SubgroupFunctor (K.family.component i.val).G)
      (E : SubgroupFunctor (K.family.component j.val).G)
      (hC : ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) y,
        K.adjusted i.val j.val C.g a y ∈ F.carrier T ↔ y ∈ E.carrier T)
      (hD : ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) y,
        K.adjusted i.val j.val D.g a y ∈ F.carrier T ↔ y ∈ E.carrier T) :
      z ∈ F.normalizer.carrier (barSpec ℝ) := by
    intro T a x hx
    have iff_mem (w : T ⟶ (K.family.component i.val).G.X) :
        (a ≫ z) * w * (a ≫ z)⁻¹ ∈ F.carrier T ↔ w ∈ F.carrier T := by
      obtain ⟨y, rfl⟩ := (K.adjusted i.val j.val C.g (a ≫ b)).surjective w
      rw [← h, hC, hD]
    refine ⟨(iff_mem x).mpr hx, (iff_mem _).mp ?_⟩
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  exact ⟨aux _ (SubgroupFunctor.range (L.part j).i) (fun T a y => (C.matchesPair T a y).1)
      (fun T a y => (D.matchesPair T a y).1),
    aux _ (SubgroupFunctor.range (L.part j).m) (fun T a y => (C.matchesPair T a y).2)
      (fun T a y => (D.matchesPair T a y).2)⟩

private theorem ambient_inner (σ : Gamma) (T : RealTest) (a : T ⟶ barSpec ℝ)
    (y : T ⟶ (K.family.component j.val).G.X) :
    K.adjusted i.val j.val C.g a y =
      (a ≫ C.ambient σ) * K.adjusted i.val j.val C.g (a ≫ galArrow σ) y * (a ≫ C.ambient σ)⁻¹ := by
  rw [KSpace.adjusted_apply, KSpace.adjusted_apply, K.frame.inner i.val j.val σ a y,
    MulAut.conj_apply]
  simp only [ambient, Component.project, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  group

private theorem ambient_cocycle (σ τ : Gamma) :
    C.ambient (σ * τ) = C.ambient σ * (galArrow σ ≫ C.ambient τ) := by
  have e : galArrow (σ * τ) = galArrow σ ≫ galArrow τ := GaloisCocycle.arrow_mul _ _ σ τ
  simp only [ambient, (K.cocycle i.val j.val).2 σ τ, e, Component.project,
    MonObj.mul_comp, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  group

private theorem shift_eq :
    L.incl i C.s = K.adjustedSpace i.val j.val C.g (𝟙 _) (L.incl j 1) := by
  simpa only [map_one, one_mul, Category.id_comp] using (C.restricts (barSpec ℝ) (𝟙 _) 1).2.1

private theorem ambient_shift (σ : Gamma) :
    L.incl i C.s = C.ambient σ * (galArrow σ ≫ L.incl i C.s) *
      (C.ambient σ ≫ (K.θ i.val).hom.hom.hom)⁻¹ := by
  have he := K.maps.compatible.2.2.1 i.val j.val σ (𝟙 _) (L.incl j 1)
  simp only [Category.id_comp] at he
  have hn : galArrow σ ≫ L.incl j 1 = L.incl j 1 := by
    rw [← inclusion_pull, MonObj.comp_one]
  rw [C.shift_eq, KSpace.adjustedSpace_pull, hn, Category.comp_id]
  simp only [KSpace.adjustedSpace, Category.id_comp]
  rw [he]
  simp only [ambient, MonObj.mul_comp, GrpObj.inv_comp]
  group

private theorem local_const (c : Gamma → L.Geo i) : IsLocallyConstant c := by
  let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    FiniteDimensional.of_injective f.toLinearMap f.injective
  have : DiscreteTopology Gamma :=
    inferInstanceAs (DiscreteTopology (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ))
  exact IsLocallyConstant.of_discrete _

theorem descent : ∃! c, C.Descent c := by
  have := (L.part i).toParabolicPair.mono_m
  choose c hc using fun σ => C.belongs C (galArrow σ) (C.ambient σ) (C.ambient_inner σ)
  refine ⟨c, ⟨hc, local_const c, ?_, ?_, ?_⟩, ?_⟩
  · intro σ τ
    apply (cancel_mono (L.part i).m.hom.hom).mp
    rw [hc, MonObj.mul_comp, hc, Category.assoc, hc, ambient_cocycle]
  · intro σ T a x
    apply (cancel_mono (L.part i).m.hom.hom).mp
    rw [(C.restricts T a x).1, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc, hc, (C.restricts T (a ≫ galArrow σ) x).1, ambient_inner]
  · intro σ
    apply eq_mul_inv_iff_mul_eq.mp
    apply L.incl_injective i
    rw [inclusion_action, hc, inclusion_pull, ← ambient_shift]
  · intro d hd
    funext σ
    exact (cancel_mono (L.part i).m.hom.hom).mp ((hd.1 σ).trans (hc σ).symm)

private theorem correction (T : RealTest) (a : T ⟶ barSpec ℝ)
    (y : T ⟶ (K.family.component j.val).G.X) :
    K.adjusted i.val j.val D.g a y =
      (a ≫ (D.g * C.g⁻¹)) * K.adjusted i.val j.val C.g (a ≫ 𝟙 _) y * (a ≫ (D.g * C.g⁻¹))⁻¹ := by
  rw [KSpace.adjusted_apply, KSpace.adjusted_apply, Category.comp_id, MonObj.comp_mul,
    GrpObj.comp_inv]
  group

theorem change_exists {c d : Gamma → L.Geo i} (hc : C.Descent c) (hd : D.Descent d) :
    ∃! m, C.Change D c d m := by
  have := (L.part i).toParabolicPair.mono_m
  obtain ⟨m, hm⟩ := C.belongs D (𝟙 _) (D.g * C.g⁻¹) (C.correction D)
  refine ⟨m, ⟨(eq_mul_inv_iff_mul_eq.mp hm).symm, ?_, ?_, ?_⟩, ?_⟩
  · intro σ
    apply (cancel_mono (L.part i).m.hom.hom).mp
    rw [hd.1, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hm, hc.1, Category.assoc, hm]
    simp only [ambient, MonObj.comp_mul, GrpObj.comp_inv]
    group
  · intro T a x
    apply (cancel_mono (L.part i).m.hom.hom).mp
    rw [(D.restricts T a x).1, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc, hm, (C.restricts T a x).1, C.correction D, Category.comp_id]
  · apply L.incl_injective i
    rw [inclusion_action, hm, C.shift_eq, D.shift_eq]
    simp only [KSpace.adjustedSpace, Category.id_comp, MonObj.mul_comp, GrpObj.inv_comp]
    group
  · intro n hn
    apply (cancel_mono (L.part i).m.hom.hom).mp
    rw [hm, hn.1, mul_inv_cancel_right]

theorem index_iff (E : L.Comparison i k) {c d : Gamma → L.Geo i}
    (hc : C.Descent c) (hd : E.Descent d) :
    j = k ↔ ∃ m : L.Geo i, ∀ σ, d σ = m * c σ * (galArrow σ ≫ m)⁻¹ := by
  constructor
  · rintro rfl
    obtain ⟨m, h, _⟩ := C.change_exists E hc hd
    exact ⟨m, h.2.1⟩
  · rintro ⟨m, hm⟩
    have he : Frame.SameImage (K.family.component i.val) (K.frame.u i.val j.val)
        (K.frame.u i.val k.val) := by
      refine ⟨E.g⁻¹ * (m ≫ (L.part i).m.hom.hom) * C.g, ?_⟩
      intro σ
      have e := hd.1 σ
      rw [hm, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hc.1] at e
      unfold ambient at e
      simp only [MonObj.comp_mul, GrpObj.comp_inv]
      rw [← mul_right_inj E.g, ← mul_left_inj (galArrow σ ≫ E.g)⁻¹, ← e]
      group
    apply Subtype.ext
    have h := K.enumerate i.val _ (K.cocycle i.val j.val) (K.fixed i.val j.val)
    exact h.unique ⟨1, fun σ => by rw [MonObj.comp_one, inv_one, one_mul, mul_one]⟩ he

end Comparison
end KLeviSpace

theorem kLeviDescent : KLeviDescentStatement := by
  intro K L i j
  refine ⟨?_, fun C => C.descent, fun C D _ _ => C.change_exists D,
    fun _ C D _ _ => C.index_iff D⟩
  obtain ⟨g, hg⟩ := L.coherent i j
  obtain ⟨e, s, h⟩ := L.restriction i j g hg
  exact ⟨⟨g, hg, e, s, h⟩⟩

end Langlands.Endoscopy.MW
