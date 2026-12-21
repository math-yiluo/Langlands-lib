import Langlands.Endoscopy.Data.Out
import Langlands.Representation.RealReductive.CompactDoubleCentralizer
import Langlands.Representation.RealReductive.CompactSubgroupConjugateProof
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Representation.RealReductive.PolynomialEnvelope

/-! # The connected centralizer of an element of a compact subgroup in a reductive matrix model -/

noncomputable section
set_option autoImplicit false

open Langlands.Endoscopy.Parameter Langlands.RealReductive

universe u

namespace Langlands.Endoscopy.Generic.MatrixLGroup

private theorem polynomial_eval_parts {n : ℕ} (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun x : Matrix (Fin n) (Fin n) ℂ =>
      (MvPolynomial.eval (fun ij => x ij.1 ij.2) p).re) ∈ RealReductive.polynomialFunctions _ ∧
    (fun x : Matrix (Fin n) (Fin n) ℂ =>
      (MvPolynomial.eval (fun ij => x ij.1 ij.2) p).im) ∈ RealReductive.polynomialFunctions _ := by
  let P := RealReductive.polynomialFunctions (Matrix (Fin n) (Fin n) ℂ)
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
  | add p q hp hq =>
    simp only [map_add, Complex.add_re, Complex.add_im]
    exact ⟨P.add_mem hp.1 hq.1, P.add_mem hp.2 hq.2⟩
  | mul_X p ij hp =>
    let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun x => x ij.1 ij.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hr := dual_mem_polynomialFunctions (Complex.reLm.comp e)
    have hi := dual_mem_polynomialFunctions (Complex.imLm.comp e)
    simp only [map_mul, MvPolynomial.eval_X, Complex.mul_re, Complex.mul_im]
    exact ⟨P.sub_mem (P.mul_mem hp.1 hr) (P.mul_mem hp.2 hi),
      P.add_mem (P.mul_mem hp.1 hi) (P.mul_mem hp.2 hr)⟩

variable {W : Type u} [Group W] {L : MatrixLGroup W}

/-- The complex polynomial equations of a reductive matrix model cut out its dual
as a real polynomial group, with the given faithful inclusion. -/
theorem IsReductiveModel.exists_realReductiveGroup (hL : L.IsReductiveModel) :
    ∃ R : RealReductiveGroup (Matrix (Fin L.n) (Fin L.n) ℂ) L.dual,
      R.toUnits = L.dual.subtype := by
  have hθ : ∀ g ∈ L.dual, (glComplex L.n).cartan g ∈ L.dual := by
    intro g hg
    obtain ⟨h, hh, he⟩ := hL.2 _ (L.dual.inv_mem hg)
    have : (glComplex L.n).cartan g = h := Units.ext ((glComplex.cartan_val _ _).trans he.symm)
    rwa [this]
  have henv : (glComplex L.n).polynomialEnvelope L.dual = L.dual := by
    refine le_antisymm ?_ ((glComplex L.n).le_polynomialEnvelope L.dual)
    intro g hg
    apply hL.1 g
    intro p hp
    obtain ⟨hr, hi⟩ := polynomial_eval_parts p
    apply Complex.ext
    · exact hg _ hr (fun y hy => congrArg Complex.re (hp y hy))
    · exact hg _ hi (fun y hy => congrArg Complex.im (hp y hy))
  exact ⟨(glComplex L.n).reductiveOfOpenEnvelope L.dual L.dual hθ hθ
    ((glComplex L.n).le_polynomialEnvelope L.dual) (by rw [henv]; simp), rfl⟩

private theorem mem_connectedCentralizer_of_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {D : Subgroup G} {s g a : G} (ha : a ∈ D) (hg : g ∈ D)
    (hc : ∀ x ∈ connectedComponentIn {x | x ∈ D ∧ s * x = x * s} 1, g * x = x * g)
    (h : ∀ y ∈ D, (∀ x ∈ connectedComponentIn
      {x | x ∈ D ∧ (a⁻¹ * s * a) * x = x * (a⁻¹ * s * a)} 1, y * x = x * y) →
      y ∈ connectedComponentIn {x | x ∈ D ∧ (a⁻¹ * s * a) * x = x * (a⁻¹ * s * a)} 1) :
    g ∈ connectedComponentIn {x | x ∈ D ∧ s * x = x * s} 1 := by
  let e := MulAut.conj a
  let S := {x | x ∈ D ∧ e.symm s * x = x * e.symm s}
  have he : Continuous e := (continuous_const.mul continuous_id).mul continuous_const
  have hmap : Set.MapsTo e (connectedComponentIn S 1)
      (connectedComponentIn {x | x ∈ D ∧ s * x = x * s} 1) := by
    have h1 : (1 : G) ∈ S := ⟨D.one_mem, by simp⟩
    apply Set.mapsTo_iff_image_subset.mpr
    refine (isPreconnected_connectedComponentIn.image e he.continuousOn).subset_connectedComponentIn
      ⟨1, mem_connectedComponentIn h1, map_one e⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxD, hxs⟩ := connectedComponentIn_subset S 1 hx
    refine ⟨D.mul_mem (D.mul_mem ha hxD) (D.inv_mem ha), ?_⟩
    simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg e hxs
  have hg' : e.symm g ∈ D := D.mul_mem (D.mul_mem (D.inv_mem ha) hg) ha
  have hcomm (x) (hx : x ∈ connectedComponentIn S 1) : e.symm g * x = x * e.symm g := by
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hc _ (hmap hx)
  simpa only [MulEquiv.apply_symm_apply] using hmap (h _ hg' hcomm)

/-- For an element of any compact subgroup of a reductive dual group, the centralizer
of its connected centralizer lies in that connected centralizer. -/
theorem IsReductiveModel.mem_connectedCentralizer_of_compact (hL : L.IsReductiveModel)
    (H : Subgroup (ComplexGL L.n)) (hH : IsCompact (H : Set (ComplexGL L.n)))
    (hle : H ≤ L.dual) {s g : ComplexGL L.n} (hs : s ∈ H) (hg : g ∈ L.dual)
    (hc : ∀ x ∈ connectedComponentIn {x | x ∈ L.dual ∧ s * x = x * s} 1, g * x = x * g) :
    g ∈ connectedComponentIn {x | x ∈ L.dual ∧ s * x = x * s} 1 := by
  obtain ⟨R, hR⟩ := hL.exists_realReductiveGroup
  have hconn : IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  let : ConnectedSpace L.dual := isConnected_iff_connectedSpace.mp hconn
  have hcr : IsCompact (H.subgroupOf L.dual : Set L.dual) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' (H : Set (ComplexGL L.n)) : Set L.dual))
    rw [Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hle hx⟩, rfl⟩)]
    exact hH
  obtain ⟨a, ha⟩ := compactSubgroupConjugate R (H.subgroupOf L.dual) hcr
  have hu : (a : ComplexGL L.n)⁻¹ * s * a ∈ R.compactToUnits.range := by
    refine ⟨⟨_, ha ⟨s, hle hs⟩ hs⟩, ?_⟩
    rw [R.compactToUnits_apply, hR]
    rfl
  have hr : R.toUnits.range = L.dual := by
    rw [hR]
    exact L.dual.subtype_range
  apply mem_connectedCentralizer_of_conj a.property hg hc
  intro y hy hyc
  have h := R.mem_connectedCentralizer_of_commute hu (g := y)
  rw [hr] at h
  exact h hy hyc

end Langlands.Endoscopy.Generic.MatrixLGroup
