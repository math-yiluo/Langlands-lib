import Langlands.Stabilization.Global.DihedralRestriction
import Langlands.Stabilization.Global.HeckeMultiplicityTrace
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # Restricting conjugate projectors and counting isotypic copies -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe k z

namespace Dihedral.Restriction

private theorem lineTrace {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] {A : Type*} (j : A → M) (dense : DenseRange j)
    (T : M →L[ℂ] M) (ht : IsTraceClass T) (v : M)
    (fix : T v = v) (line : ∀ a, ∃ c : ℂ, T (j a) = c • v) :
    operatorTrace T = if v ≠ 0 then 1 else 0 := by
  let U := ℂ ∙ v
  have hr (x : M) : T x ∈ U := by
    refine dense.induction_on (p := fun y => T y ∈ U) x
      (U.closed_of_finiteDimensional.preimage T.continuous) ?_
    intro a
    obtain ⟨c, hc⟩ := line a
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  have h := operatorTrace_eq_trace_of_range T ht (LinearMap.id : M →ₗ[ℂ] M)
    Function.injective_id U LinearMap.id (fun x => ⟨T x, hr x, rfl⟩) (by
      intro w
      change T w.val = w.val
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.property
      rw [← hc, map_smul, fix])
  rw [h, LinearMap.trace_id]
  by_cases hv : v = 0
  · simp [U, hv]
  · simp [U, hv, finrank_span_singleton hv]

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {D : HeckeDiscrete X} {t : ℝ} {c : Class X} (L : Restriction D t c)

private def translate (g : Matrices F) (φ : L.forms) : L.forms :=
  ⟨_, L.right g φ⟩

private theorem restrict_ne (χ : (Adeles F)ˣ →* ℂˣ) (Φ : L.forms)
    (hΦ : Φ.val 1 ≠ 0) (supp : ∀ y, Φ.val y ≠ 0 → χ (Matrix.GeneralLinearGroup.det y) = 1)
    (g : Matrices F) (s : ℂ) (hs : (χ (Matrix.GeneralLinearGroup.det g) : ℂ) = s)
    (hq : s = 1 → ∃ q : GL (Fin 2) F,
      Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (diagonal F) q) =
      Matrix.GeneralLinearGroup.det g) :
    L.res (translate L g Φ) ≠ 0 ↔ s = 1 := by
  constructor
  · intro hn
    rw [Ne, L.kernel, not_forall] at hn
    obtain ⟨x, hx⟩ := hn
    have he := supp (L.embed x * g) hx
    rw [map_mul, (L.image _).mp ⟨x, rfl⟩, one_mul] at he
    rw [← hs, he, Units.val_one]
  · intro h hz
    obtain ⟨q, hq'⟩ := hq h
    let y := Matrix.GeneralLinearGroup.map (diagonal F) q
    have hy : Matrix.GeneralLinearGroup.det (y * g⁻¹) = 1 := by
      rw [map_mul, map_inv, show Matrix.GeneralLinearGroup.det y = _ from hq', mul_inv_cancel]
    obtain ⟨x, hx⟩ := (L.image _).mpr hy
    have hzero : Φ.val (L.embed x * g) = 0 := (L.kernel _).mp hz x
    rw [hx, inv_mul_cancel_right] at hzero
    have hr := L.rational Φ q 1
    rw [mul_one] at hr
    exact hΦ (hr.symm.trans hzero)

private theorem conjugate (Φ : L.forms) (coeff : L.forms →ₗ[ℂ] ℂ) (p u : X.D.space)
    (proj : ∀ (φ : L.forms) y, (∫ x, p.val x * φ.val (y * L.embed x) ∂Measure.haar) =
      coeff φ * Φ.val y)
    (g : Matrices F) (a : AdelicGroupPoints F X.G ≃ᵐ AdelicGroupPoints F X.G)
    (pres : MeasurePreserving a Measure.haar Measure.haar)
    (ha : ∀ x, L.embed x * g = g * L.embed (a x)) (hu : ∀ x, u.val x = p.val (a x))
    (φ : L.forms) :
    D.operator id t c u (L.res (translate L g φ)) = coeff φ • L.res (translate L g Φ) := by
  obtain ⟨ψ, hψ, he⟩ := L.integrated u (translate L g φ)
  rw [hψ, ← map_smul]
  apply congrArg L.res
  apply Subtype.ext
  funext y
  change ψ.val y = coeff φ * Φ.val (y * g)
  rw [he, ← proj, ← pres.integral_comp' (fun x => p.val x * φ.val (y * g * L.embed x))]
  apply integral_congr_ae
  filter_upwards with x
  change u.val x * φ.val (y * L.embed x * g) = p.val (a x) * φ.val (y * g * L.embed (a x))
  rw [hu, mul_assoc, ha, mul_assoc]

end Dihedral.Restriction

open Dihedral

/-- A determinant-one restriction of the conjugate projector has trace
one on positive tuples and zero on negative tuples. -/
theorem dihedralRestriction : DihedralRestrictionStatement.{k,z} := by
  intro F _ _ X _ _ D t c L S f R data tc l m copy counts
  obtain ⟨χ, Φ, coeff, p, -, -, hΦ, norm, supp, proj, test⟩ := data
  funext b
  obtain ⟨g, a, h, u, hs, hq, pres, ha, hu, prod, delta⟩ := test b
  have act := Restriction.conjugate L Φ coeff p (includeLevel u) proj g a pres ha hu
  have hfix := act Φ
  rw [norm, one_smul] at hfix
  have tr := Restriction.lineTrace L.res L.dense _ (tc _) _ hfix (by
    intro φ
    let ψ := Restriction.translate L g⁻¹ φ
    have he : Restriction.translate L g ψ = φ := by
      apply Subtype.ext
      funext y
      change φ.val (y * g * g⁻¹) = φ.val y
      rw [mul_inv_cancel_right]
    exact ⟨coeff ψ, by simpa only [he] using act ψ⟩)
  simp only [Restriction.restrict_ne L χ Φ hΦ supp g _ hs hq] at tr
  obtain ⟨J, mem, cnt⟩ := counts b
  have hsum := (D.fibreTrace id t c (includeLevel u) (tc _)).2
  have ev (i : D.parts id t c) :
      D.character i.val (includeLevel u) = if l i = some b then 1 else 0 := by
    rw [copy i h u prod]
    cases hl : l i <;> simp [delta]
  have fin : HasSum (fun i : D.parts id t c =>
      (D.mult i.val : ℂ) * D.character i.val (includeLevel u)) (m b : ℂ) := by
    rw [cnt, Nat.cast_sum]
    have he : ∑ i ∈ J, (D.mult i.val : ℂ) * D.character i.val (includeLevel u) =
        ∑ i ∈ J, (D.mult i.val : ℂ) := Finset.sum_congr rfl fun i hi => by
      rw [ev, ite_eq_left ((mem i).mp hi), mul_one]
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [ev, ite_eq_right (mt (mem i).mpr hi), mul_zero]
  have hm := (fin.unique hsum).trans tr
  change m b = if R.globalSign b = 1 then 1 else 0
  split <;> rename_i hb <;> simp [hb] at hm <;> exact hm

end Langlands.Stabilization.Global
