import Langlands.Endoscopy.Weighted.LeviNormalSpan
import Langlands.Endoscopy.Weighted.RootWeightProof
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.LinearAlgebra.GMFamilyGramCoordinates

/-! # Regrouping the signed segment expansion by intermediate Levis -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily BasisRestriction LogGerm LocalField Unramified

universe u r

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a U : Submodule ℝ E} {Ω I : Type}

omit [FiniteDimensional ℝ E] in
private theorem dim_selection {x : Ω → E} {s : Finset Ω}
    (hi : LinearIndependent ℝ (fun i : s => x i)) :
    finrank ℝ (Submodule.span ℝ (x '' (s : Set Ω))) = s.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card hi).trans (Fintype.card_coe s)

private theorem span_of_index {x : Ω → E} (s : Index U (finrank ℝ U) x) :
    U = Submodule.span ℝ (x '' (s.val : Set Ω)) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact s.prop.2.1 i hi
  · exact (dim_selection s.prop.2.2).trans s.prop.1

/-- Forgetting the Levi maps the disjoint union of its basis sets bijectively
onto the independent selections. -/
private theorem regroup [Fintype Ω] (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {α : Ω → E} (hα : ∀ i, α i ∈ R) (w : Finset Ω → ℂ)
    (hw : ∀ s : Finset Ω, ¬ LinearIndependent ℝ (fun i : s => directions a α i) → w s = 0) :
    ∑ s, w s = ∑ L : leviSpaces R a,
      ∑ s : Index (normal a L.val) (finrank ℝ (normal a L.val)) (directions a α), w s.val := by
  let B (L : leviSpaces R a) := Index (normal a L.val) (finrank ℝ (normal a L.val))
    (directions a α)
  let f : (Σ L, B L) → Finset Ω := fun p => p.2.val
  have uniq := normalSpan E R a hR ha Ω α hα
  have inj : Function.Injective f := by
    rintro ⟨L, s⟩ ⟨M, t⟩ (he : s.val = t.val)
    have hLM : L = M := (uniq s.val).unique (span_of_index s) (he.symm ▸ span_of_index t)
    subst M
    exact congrArg (Sigma.mk L) (Subtype.ext he)
  have hz : ∀ s ∉ Set.range f, w s = 0 := by
    intro s hs
    apply hw
    intro hi
    obtain ⟨L, hL, -⟩ := uniq s
    have hc : s.card = finrank ℝ (normal a L.val) := by
      rw [hL, dim_selection hi]
    have hm (i) (h : i ∈ s) : directions a α i ∈ normal a L.val := by
      rw [hL]
      exact Submodule.subset_span ⟨i, h, rfl⟩
    exact hs ⟨⟨L, s, hc, hm, hi⟩, rfl⟩
  rw [← Fintype.sum_of_injective f inj (fun p => w (f p)) w hz (fun _ => rfl), Fintype.sum_sigma]

private theorem project_direction (ha : IsLeviSpace R a) {α : Ω → E} (hα : ∀ i, α i ∈ R)
    (i : Ω) : (relativeSpace R a).starProjection (directions a α i) = directions a α i := by
  apply Submodule.starProjection_eq_self_iff.mpr
  refine Submodule.mem_inf.mpr ⟨(restrictedRoot a (α i)).property, ?_⟩
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [directions, inner_restrictedRoot (centralSpace_le_of_isLeviSpace ha hy)]
  exact inner_eq_zero_of_mem_centralSpace (hα i) hy

omit [FiniteDimensional ℝ E] in
private theorem signed_gram {J : Type} [Fintype J] (v : J → E) (hi : LinearIndependent ℝ v)
    (c : J → ℝ) :
    gramVolume (fun j => c j • v j) * (∏ j, Real.sign ⟪v j, c j • v j⟫) =
      gramVolume v * ∏ j, c j := by
  have hv := gramVolume_transform v (Matrix.diagonal c)
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.det_diagonal, Finset.abs_prod] at hv
  rw [hv, mul_comm _ (gramVolume v), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [real_inner_smul_right]
  have hp := real_inner_self_pos.mpr (hi.ne_zero j)
  rcases lt_trichotomy (c j) 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h hp), abs_of_neg h, mul_neg_one, neg_neg]
  · simp [h]
  · rw [Real.sign_of_pos (mul_pos h hp), abs_of_pos h, mul_one]

variable [Fintype I] {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [FiniteDimensional ℝ E] in
private theorem basis_value [Fintype Ω] (U : Submodule ℝ E) (x : Ω → E) (χ : Ω → I → ℤ)
    (c : Ω → ℝ) (S : Finset (I → ℤ))
    (h : ∀ s : Index U (finrank ℝ U) x, Permitted S (χ ∘ enumerate s)) (b : Torus F I) :
    (basisSum U x (fun i => c i • x i) χ S h).value b =
      ∑ s : Index U (finrank ℝ U) x,
        ((gramVolume (fun i : s.val => x i) * ∏ i ∈ s.val, parameters χ c b i : ℝ) : ℂ) := by
  simp only [basisSum, BasisSum.value, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  let e := (Fintype.equivFinOfCardEq (α := ↥s.val) (n := finrank ℝ U)
    (by simpa using s.prop.1)).symm
  let v : s.val → E := fun i => x i
  have hi : LinearIndependent ℝ (v ∘ e) := s.prop.2.2.comp e e.injective
  change ((gramVolume (fun j => c (enumerate s j) • (v ∘ e) j) *
    ∏ j, Real.sign ⟪(v ∘ e) j, c (enumerate s j) • (v ∘ e) j⟫ : ℝ) : ℂ) *
      monomial (χ ∘ enumerate s) b = _
  have hprod : (∏ j, parameters χ c b (enumerate s j)) = ∏ i ∈ s.val, parameters χ c b i :=
    (Equiv.prod_comp e (fun i => parameters χ c b i.val)).trans (Finset.prod_coe_sort _ _)
  rw [signed_gram _ hi (fun j => c (enumerate s j)), gramVolume_reindex, ← hprod]
  simp only [monomial, parameters, Function.comp_apply, Finset.prod_mul_distrib,
    Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, v]

/-- Group the signed segment expansion by the unique normal space of each
independent selection. -/
theorem signedLevi : SignedLeviStatement.{u,r} := by
  intro E _ _ _ R a hR ha H hH G hG Ω I _ _ α hα χ c S h F _ _ _ _ b
  rw [signedSegments E R a hR ha H hH Ω α hα (parameters χ c b)]
  rw [regroup hR ha hα _ ?_]
  · apply Finset.sum_congr rfl
    intro L _
    obtain ⟨hle, hL⟩ := (mem_leviSpaces_iff hR ha L.val).mp L.prop
    rw [basis_value, Finset.sum_mul,
      twistedWeight_eq_projectedWeight_of_heightsUnder weightHull hR hL hR ha hle
        (hG L).1 hH (hG L).2]
    apply Finset.sum_congr rfl
    intro s _
    simp only [piece, project_direction ha hα, ← span_of_index s,
      relativeSpace_inf_normal_orthogonal R hle, Complex.ofReal_mul]
    rfl
  · intro s hs
    have hz : gramVolume (fun i : s => directions a α i) = 0 :=
      not_ne_iff.mp (mt (gramVolume_ne_zero_iff _).mp hs)
    simp only [piece, project_direction ha hα, hz, zero_mul, Complex.ofReal_zero]

/-- The normal space parametrization and the intermediate Levi weight expansion. -/
theorem leviWeight : LeviWeightStatement.{u,r} := ⟨normalSpan, signedLevi⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
