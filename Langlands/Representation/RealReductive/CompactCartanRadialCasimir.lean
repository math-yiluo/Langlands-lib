import Langlands.Algebra.HarishChandra.HighestWeightCasimir
import Langlands.Representation.RealReductive.ComplexCartanTraceDual
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.TraceCasimirRadialRepresentative

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Algebra.LieCasimir Langlands.Archimedean LieModule

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private dualBasis_mem_neg_weightSpace from
  Langlands.Algebra.HarishChandra.HighestWeightCasimir

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- The quadratic contribution from the trace form on the complex Cartan. -/
def compactCartanCasimir (h𝔱 : R.IsCartanSubalgebra 𝔱) : U :=
  casimirImage (R.complexCartanTraceForm 𝔱) (R.complexCartanTraceForm_nondegenerate h𝔱)
    (Module.finBasis ℂ H) ((ι).comp (H).incl)

/-- The radial representative on a compact Cartan is its quadratic Casimir together with
one trace-dual first-order term per positive root. -/
def compactCartanRadialCasimir (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (b : R.cartanSubgroup 𝔱) : U :=
  R.compactCartanCasimir h𝔱.1 + ∑ β ∈ R.positiveRootsFinset h𝔱 hΔ,
    (((R.cartanRootCharacter 𝔱 β b : ℂ) + 1) / ((R.cartanRootCharacter 𝔱 β b : ℂ) - 1)) •
      ι (R.complexCartanTraceDual h𝔱.1 (R.complexCartanForm β)).val

variable {Y₀ : R.complexCartanSubalgebra 𝔱} (S : SortedWeightBasis (R.complexCartanSubalgebra 𝔱) Y₀)
  {α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ} (hw : ∀ i, S.w i = R.complexCartanForm (α i))

local notation "d" => LinearMap.BilinForm.dualBasis (RealReductiveGroup.complexTraceForm R)
  (RealReductiveGroup.complexTraceForm_nondegenerate R) (SortedWeightBasis.b S)

include hw in
private theorem weight_zero_iff (i : Fin S.n) : S.w i = 0 ↔ α i = 0 := by
  constructor
  · intro h
    ext Y
    have he := congrFun (hw i) (R.complexCartanOne Y)
    simpa only [h, Pi.zero_apply, R.complexCartanForm_one, LinearMap.zero_apply] using he.symm
  · intro h
    simp [hw i, h, complexCartanForm]

include hw in
private theorem dualBasis_mem_opposite_rootSpace (i : Fin S.n) :
    d i ∈ R.cartanRootSpace 𝔱 (-α i) := by
  have hd := dualBasis_mem_neg_weightSpace S R.complexTraceForm R.complexTraceForm_nondegenerate
    R.complexTraceForm_invariant i
  refine (R.mem_cartanRootSpace 𝔱).mpr fun Y => ?_
  simpa only [Pi.neg_apply, hw i, R.complexCartanForm_one, LieSubalgebra.coe_bracket_of_module,
    R.coe_complexCartanOne, LinearMap.neg_apply] using
    (mem_weightSpace _ _).mp hd (R.complexCartanOne Y)

open scoped Classical in
include hw in
private theorem compactCartanCasimir_eq_sum_zero (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (hb : ∀ i, S.b i ∈ R.cartanRootSpace 𝔱 (α i)) :
    R.compactCartanCasimir h𝔱 =
      ∑ i ∈ Finset.univ.filter (fun i => α i = 0), ι (S.b i) * ι (d i) := by
  classical
  let J := {i : Fin S.n // α i = 0}
  let b₀ (i : J) : H := ⟨S.b i, by
    have hi := hb i
    rwa [i.property, R.cartanRootSpace_zero_eq_complexCartan h𝔱] at hi⟩
  let d₀ (i : J) : H := ⟨d i, by
    have hi := R.dualBasis_mem_opposite_rootSpace S hw i
    rwa [i.property, neg_zero, R.cartanRootSpace_zero_eq_complexCartan h𝔱] at hi⟩
  have hli : LinearIndependent ℂ b₀ :=
    LinearIndependent.of_comp (H).incl.toLinearMap
      (S.b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b₀) := by
    intro Y _
    have he : (∑ i : J, S.b.repr Y.val i • b₀ i) = Y := by
      apply Subtype.ext
      change (H).incl.toLinearMap (∑ i : J, S.b.repr Y.val i • b₀ i) = Y.val
      simp only [map_sum, map_smul]
      change ∑ i : J, S.b.repr Y.val i • S.b i = Y.val
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => α i = 0)
        (by simp) (fun i => S.b.repr Y.val i • S.b i)]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans (S.b.sum_repr Y.val)
      intro i _ hi
      have hne : α i ≠ 0 := by simpa using hi
      have hw₀ : S.w i ≠ 0 := fun h => hne ((R.weight_zero_iff S hw i).mp h)
      rw [S.repr_eq_zero_of_mem (R.isLieAbelian_complexCartan h𝔱) Y.property i hw₀, zero_smul]
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let c := Module.Basis.mk hli hsp
  have hdual : (R.complexCartanTraceForm 𝔱).dualBasis
      (R.complexCartanTraceForm_nondegenerate h𝔱) c = d₀ := by
    apply (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).mpr
    intro i j
    rw [show c j = b₀ j from Module.Basis.mk_apply _ _ _]
    change R.complexTraceForm (d i) (S.b j) = _
    rw [form_dual_left_eq_repr, Module.Basis.repr_self_apply]
    by_cases hj : (j : Fin S.n) = i
    · rw [ite_eq_left hj, ite_eq_left (Subtype.ext hj : j = i)]
    · rw [ite_eq_right hj, ite_eq_right (fun h : j = i => hj (congrArg Subtype.val h))]
  rw [compactCartanCasimir, casimirImage_basis_independent _ _ _ c, casimirImage, hdual]
  simp only [c, Module.Basis.mk_apply, LieHom.comp_apply, b₀, d₀, LieSubalgebra.coe_incl]
  exact (Finset.sum_subtype _ (by simp) (fun i => ι (S.b i) * ι (d i))).symm

private theorem pairedRootCasimirCoefficient (z : ℂ) (hz : z ≠ 0) (h₁ : z ≠ 1) :
    z / (z - 1) - z⁻¹ / (z⁻¹ - 1) = (z + 1) / (z - 1) := by
  have hzi : z⁻¹ ≠ 1 := by simpa using h₁
  field_simp [hz, sub_ne_zero.mpr h₁, sub_ne_zero.mpr hzi]; ring

/-- Radial evaluation of the trace Casimir on a conjugation-invariant germ based at a
regular point of a compact Cartan. -/
theorem envelopingTestAction_traceCasimir_eq_compactCartanRadialCasimir
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (b : R.cartanSubgroup 𝔱)
    (hb : R.IsRegular ((b : R.zeroGroup) : G)) (f : R.smoothTestFunctions)
    (hf : IsConjugationInvariantNear (f : G → ℂ) ((b : R.zeroGroup) : G)) :
    (R.envelopingTestAction R.traceCasimir.val f : G → ℂ) ((b : R.zeroGroup) : G) =
      (R.envelopingTestAction (R.compactCartanRadialCasimir h𝔱 hΔ b) f : G → ℂ)
        ((b : R.zeroGroup) : G) := by
  classical
  have hpos : ∃ X₀, R.IsRegularElement 𝔱 X₀ ∧ Δ = R.positiveRootsOf 𝔱 X₀ := hΔ
  let X₀ := hpos.choose
  have hX₀ : R.IsRegularElement 𝔱 X₀ := hpos.choose_spec.1
  have hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀ := hpos.choose_spec.2
  obtain ⟨S, α, hw, hS, hcover⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let P := R.positiveRootsFinset h𝔱 hΔ
  let χ (β : 𝔱 →ₗ[ℝ] ℂ) := (R.cartanRootCharacter 𝔱 β b : ℂ)
  let V (β : 𝔱 →ₗ[ℝ] ℂ) := ι (R.complexCartanTraceDual h𝔱.1 (R.complexCartanForm β)).val
  let F (β : 𝔱 →ₗ[ℝ] ℂ) := (χ β / (χ β - 1)) • V β
  let t (i : Fin S.n) := if α i = 0 then 1 else χ (α i)
  have ht_zero (i : Fin S.n) (hi : α i = 0) : t i = 1 := by simp [t, hi]
  have ht_nonzero (i : Fin S.n) (hi : α i ≠ 0) : t i = χ (α i) := by simp [t, hi]
  have hroot (i : Fin S.n) (hi : α i ≠ 0) : R.IsCartanRoot 𝔱 (α i) :=
    ⟨hi, fun h => S.b.ne_zero i (by simpa [h] using hS i)⟩
  have hzero (i : Fin S.n) : t i = 1 ↔ α i = 0 := by
    by_cases hi : α i = 0
    · simp [hi, ht_zero i hi]
    · rw [ht_nonzero i hi]
      have hχ := R.cartanRootCharacter_ne_one_at_regular h𝔱.isThetaStableCartan (hroot i hi) b hb
      exact ⟨fun h => False.elim (hχ h), fun h => False.elim (hi h)⟩
  have ht (i : Fin S.n) : R.complexAdjoint ((b : R.zeroGroup) : G) (S.b i) = t i • S.b i := by
    by_cases hi : α i = 0
    · rw [ht_zero i hi, one_smul]
      exact R.complexAdjoint_fixes_complexCartan (R.mem_cartanSubgroup.mp b.property)
        ⟨S.b i, by
          have hm := hS i
          rw [hi, R.cartanRootSpace_zero_eq_complexCartan h𝔱.1] at hm
          exact hm⟩
    · rw [ht_nonzero i hi]
      exact complexAdjoint_eq_rootCharacter_smul h𝔱.isThetaStableCartan (hroot i hi) b (hS i)
  rw [R.envelopingTestAction_traceCasimir_eq_radialRepresentative _ f hf S.b t ht]
  refine congrArg (fun z : U => (R.envelopingTestAction z f : G → ℂ) ((b : R.zeroGroup) : G)) ?_
  let dual := R.complexTraceForm.dualBasis R.complexTraceForm_nondegenerate S.b
  simp only [traceCasimirRadialRepresentative, compactCartanRadialCasimir]
  -- The generic representative uses classical equality on the basis index.
  have hdec : (fun a b : Fin S.n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin S.n)) :=
    Subsingleton.elim _ _
  rw [hdec, ← Finset.sum_filter_add_sum_filter_not _ (fun i => α i = 0)]
  refine congrArg₂ (fun x y : U => x + y) ?_ ?_
  · rw [R.compactCartanCasimir_eq_sum_zero S hw h𝔱.1 hS]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi₀ : α i = 0 := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left ((hzero i).mpr hi₀)]
  trans ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0), F (α i)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hn := (Finset.mem_filter.mp hi).2
    have hpair : R.complexTraceForm (S.b i) (dual i) = 1 :=
      (R.complexTraceForm_comm _ _).trans (by rw [form_dual_left_eq_repr]; simp)
    rw [ite_eq_right (mt (hzero i).mp hn), ht_nonzero i hn,
      R.bracket_eq_complexCartanTraceDual h𝔱.1 (hS i)
        (R.dualBasis_mem_opposite_rootSpace S hw i) hpair]
  let positiveIndices := Finset.univ.filter fun i => α i ∈ Δ
  let negativeIndices := Finset.univ.filter fun i => -α i ∈ Δ
  have hne_pos {β : 𝔱 →ₗ[ℝ] ℂ} (hβ : β ∈ Δ) : β ≠ 0 := (hΔ.isRoot R 𝔱 hβ).1
  have hdis : Disjoint positiveIndices negativeIndices := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have hp := (Finset.mem_filter.mp hi).2
    have hn := (Finset.mem_filter.mp hj).2
    rw [hΔX₀] at hp hn
    have hp' : 0 < (α i X₀).im := hp.2
    have hn' : 0 < (-α i X₀).im := by simpa only [LinearMap.neg_apply] using hn.2
    rw [Complex.neg_im] at hn'
    exact (not_lt_of_ge hp'.le) (neg_pos.mp hn')
  have hpart : Finset.univ.filter (fun i => α i ≠ 0) = positiveIndices ∪ negativeIndices := by
    ext i
    simp only [positiveIndices, negativeIndices, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hi => R.mem_or_neg_mem_of_isPositiveSystem h𝔱 hΔ (hroot i hi), ?_⟩
    rintro (hi | hi)
    · exact hne_pos hi
    · exact fun hz => hne_pos hi (by simp [hz])
  have hindex (i j : Fin S.n) (hi : α i ≠ 0) (he : α i = α j) : i = j := by
    apply S.line i j (fun h => hi ((R.weight_zero_iff S hw i).mp h))
    rw [hw i, hw j, he]
  have hp : ∑ i ∈ positiveIndices, F (α i) = ∑ β ∈ P, F β := by
    refine Finset.sum_bij (fun i _ => α i) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun _ hi => (R.mem_positiveRootsFinset h𝔱 hΔ).mpr (Finset.mem_filter.mp hi).2
    · exact fun i hi j _ he => hindex i j (hne_pos (Finset.mem_filter.mp hi).2) he
    · intro β hβ
      have hm := (R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ
      obtain ⟨i, hi⟩ := hcover β (hΔ.isRoot R 𝔱 hm)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hm⟩, hi⟩
  have hn : ∑ i ∈ negativeIndices, F (α i) = ∑ β ∈ P, F (-β) := by
    refine Finset.sum_bij (fun i _ => -α i) ?_ ?_ ?_ (fun i _ => by rw [neg_neg])
    · exact fun _ hi => (R.mem_positiveRootsFinset h𝔱 hΔ).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j _ he
      exact hindex i j (fun hz => hne_pos (Finset.mem_filter.mp hi).2 (by simp [hz]))
        (neg_injective he)
    · intro β hβ
      have hm := (R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ
      obtain ⟨i, hi⟩ := hcover (-β) (compactCartanRootNegation R 𝔱 h𝔱 β (hΔ.isRoot R 𝔱 hm)).2
      have he : -α i = β := by rw [hi, neg_neg]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hm⟩, he⟩
  rw [hpart, Finset.sum_union hdis, hp, hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hrootβ := hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ)
  have hχ : χ (-β) = (χ β)⁻¹ := by
    simpa only [χ, Units.val_inv_eq_inv_val] using congrArg Units.val (R.cartanRootCharacter_neg
      (R.daggerLie_mem_of_isThetaStableCartan h𝔱.isThetaStableCartan) β b)
  have hV : V (-β) = -V β := by
    have he : R.complexCartanForm (-β) = -R.complexCartanForm β := by
      apply R.complexCartan_ext
      simp [R.complexCartanForm_one]
    simp only [V, he, map_neg]
    exact map_neg ι ((R.complexCartanTraceDual h𝔱.1 (R.complexCartanForm β)).val)
  change F β + F (-β) = ((χ β + 1) / (χ β - 1)) • V β
  simp only [F, hχ, hV, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  rw [pairedRootCasimirCoefficient (χ β) (Units.ne_zero _)
    (R.cartanRootCharacter_ne_one_at_regular h𝔱.isThetaStableCartan hrootβ b hb)]

end Langlands.RealReductive.RealReductiveGroup
