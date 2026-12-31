import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalParameterCompatibility
import Langlands.Representation.RealReductive.CayleyCharacterCount
import Langlands.Representation.RealReductive.InducedCharacterDistributionProof

/-! # Unitary equivalence from conjugation of inducing character terms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open MeasureTheory Langlands.RealReductive Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped Classical
open private hasGlobalTrace_iff globalIntegratedOperator
  from Langlands.Representation.RealReductive.GlobalCharacterProof
open private hasGlobalCharacter_of_summand
  from Langlands.Representation.RealReductive.FullSliceCharacterSum

universe u v w w' k i

variable {G : Type v} [Group G] [TopologicalSpace G]

private theorem orthogonalSumEquiv {π : HilbertRepresentation.{v,w} G}
    {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,k} G}
    (h : π.IsOrthogonalSumOf τ) :
    ∃ e : lp (fun a => (τ a).Space) 2 ≃ₗᵢ[ℂ] π.Space,
      ∀ (g : G) (x y : lp (fun a => (τ a).Space) 2),
        (∀ a, y a = (τ a).action g (x a)) → e y = π.action g (e x) := by
  obtain ⟨j, hj, ho, hs⟩ := h
  have horth : OrthogonalFamily ℂ (fun a => (τ a).Space) j := fun _ _ => ho _ _
  have he : Function.Surjective horth.linearIsometry := by
    intro v
    obtain ⟨x, rfl⟩ := hs v
    refine ⟨⟨x, by apply memℓp_gen; exact Summable.of_finite⟩, ?_⟩
    rw [horth.linearIsometry_apply, tsum_fintype]
  refine ⟨LinearIsometryEquiv.ofSurjective horth.linearIsometry he, ?_⟩
  intro g x y hy
  change horth.linearIsometry y = π.action g (horth.linearIsometry x)
  rw [horth.linearIsometry_apply, horth.linearIsometry_apply, tsum_fintype, tsum_fintype, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hy, (hj a).2]

private theorem equiv_of_common_sum {π : HilbertRepresentation.{v,w} G}
    {π' : HilbertRepresentation.{v,w'} G}
    {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,k} G}
    (h : π.IsOrthogonalSumOf τ) (h' : π'.IsOrthogonalSumOf τ) : IsUnitaryEquivalent π π' := by
  obtain ⟨e, he⟩ := orthogonalSumEquiv h
  obtain ⟨e', he'⟩ := orthogonalSumEquiv h'
  refine ⟨e.symm.trans e', fun g v => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective v
  let y : lp (fun a => (τ a).Space) 2 :=
    ⟨fun a => (τ a).action g (x a), by apply memℓp_gen; exact Summable.of_finite⟩
  rw [← he g x y (fun _ => rfl)]
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] using
    he' g x y (fun _ => rfl)

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

private theorem inducedCharacter_eq_of_conj (h₀ : R.zeroGroup = ⊤)
    (hc : ∀ x y : P.leviSubgroup, Commute x y)
    {Θ Θ' : P.zeroLevi.zeroGroup → ℂ} {ν ν' : P.ComplexDual} (w : G)
    (hw : ∀ x : P.leviSubgroup, ∃ y : P.leviSubgroup, (y : G) = w * (x : G) * w⁻¹ ∧
      P.inducingCharacterTerm Θ ν x = P.inducingCharacterTerm Θ' ν' y) :
    P.inducedCharacter Θ ν = P.inducedCharacter Θ' ν' := by
  choose F hF he using hw
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    have he' := congrArg (fun z : P.leviSubgroup => (z : G)) h
    rw [hF, hF] at he'
    exact mul_left_cancel (mul_right_cancel he')
  funext g
  unfold ParabolicPair.inducedCharacter
  split
  · rename_i h
    let s := h.2.choose
    have hs : P.IsLeviClassRepresentatives g s := h.2.choose_spec
    have hm : s.image F ⊆ s := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, hk⟩ := hs.1 x hx
      let u : R.zeroGroup := ⟨w, by rw [h₀]; trivial⟩
      have hy : (F x : G) = (((u * k) * g * (u * k)⁻¹ : R.zeroGroup) : G) := by
        rw [hF, hk]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
        rfl
      obtain ⟨z, ⟨hz, m, hm⟩, _⟩ := hs.2 (u * k) (hy ▸ (F x).property)
      have hz' : z = F x := by
        apply Subtype.ext
        rw [hm, ← hy]
        exact congrArg Subtype.val ((hc m (F x)).mul_inv_cancel)
      exact hz' ▸ hz
    have him : s.image F = s := Finset.eq_of_subset_of_card_le hm
      (Finset.card_image_of_injective s hinj).ge
    congr 1
    exact (Finset.sum_congr (s₁ := s) rfl (fun x _ => he x)).trans
      ((Finset.sum_image (f := P.inducingCharacterTerm Θ' ν') hinj.injOn).symm.trans
        (congrArg (fun t => ∑ x ∈ t, P.inducingCharacterTerm Θ' ν' x) him))
  · rfl

private theorem split_eq_one (hs : R.lieSplitComponent = ⊥) (a : R.splitComponent) :
    (a : G) = 1 := by
  obtain ⟨X, hX, ha⟩ := R.mem_splitComponent.mp a.property
  rw [hs, Submodule.mem_bot] at hX
  rw [← ha, hX, R.exp_zero]

private theorem character_induction [MeasurableSpace G] [BorelSpace G]
    (hR : R.IsConnectedRealPoints) (hs : R.lieSplitComponent = ⊥) (h₀ : R.zeroGroup = ⊤)
    {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hd : P.IsBasicData δ ν) {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {Θ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := P.zeroLevi) δ 1 μM Θ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hπ : HasGlobalCharacter R (P.normalizedInduction δ ν) (μ.map (R.fullSliceEquiv h₀)))
    (f : GlobalTestFunction R) :
    character (P.normalizedInduction δ ν) (μ.map (R.fullSliceEquiv h₀)) f =
      ∫ g : R.zeroGroup, f.val (g : G) * P.inducedCharacter Θ ν g ∂μ := by
  let π := P.normalizedInduction δ ν
  let e := R.fullSliceEquiv h₀
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hf : f.val ∈ TestFunction R 1 := (R.mem_testFunction_of_fullSlice h₀ hs).mpr f.property
  have ht := inducedCharacterDistribution R hR P δ ν hd μM inferInstance 1 Θ hΘ 1
    (by intro a x; simp [split_eq_one hs a]) μ inferInstance f.val hf
  refine ((hasGlobalTrace_iff R π (μ.map e) f _).mp (hπ.2.1 f)).2.symm.trans ?_
  refine Eq.trans ?_ ((hasTraceOn_iff_integratedOperator π μ (⟨f.val, hf⟩ : TestFunction R 1) _).mp
    ht.2).2
  apply congrArg operatorTrace
  ext1 x
  change (∫ g : G, f.val g • π.action g x ∂μ.map e) =
    ∫ g : R.zeroGroup, f.val (g : G) • π.action g x ∂μ
  exact e.toHomeomorph.measurableEmbedding.integral_map (μ := μ) (fun g : G => f.val g • π.action g x)

set_option maxHeartbeats 1200000 in
/-- For an abelian Levi, conjugate inducing terms give the same unitary induction
up to isometric intertwining, without any regularity condition on the parameters. -/
theorem isUnitaryEquivalent_of_conj_inducingCharacterTerm
    (hR : R.IsConnectedRealPoints) (hs : R.lieSplitComponent = ⊥)
    (hc : ∀ x y : P.leviSubgroup, Commute x y)
    {δ δ' : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν ν' : P.ComplexDual}
    (hd : P.IsBasicData δ ν) (hd' : P.IsBasicData δ' ν')
    (hν : ∀ X, (ν X).re = 0) (hν' : ∀ X, (ν' X).re = 0)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {Θ Θ' : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := P.zeroLevi) δ 1 μM Θ)
    (hΘ' : IsRegularCharacterFunction (R := P.zeroLevi) δ' 1 μM Θ') (w : G)
    (hw : ∀ x : P.leviSubgroup, ∃ y : P.leviSubgroup, (y : G) = w * (x : G) * w⁻¹ ∧
      P.inducingCharacterTerm Θ ν x = P.inducingCharacterTerm Θ' ν' y) :
    IsUnitaryEquivalent (P.normalizedInduction δ ν) (P.normalizedInduction δ' ν') := by
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let := R.locallyCompactSpace_zeroGroup
  have hI := connectedRealPointsInnerType A G R hR
  have h₀ : R.zeroGroup = ⊤ := by
    refine eq_top_iff.mpr fun g _ => ?_
    have hg := R.zeroProjection_mul_splitProjection hI g
    rw [split_eq_one hs, mul_one] at hg
    exact hg ▸ (R.zeroProjection hI g).property
  let μ : Measure R.zeroGroup := Measure.haar
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  have hπ := P.hasGlobalCharacter_normalizedInduction δ ν hI hd.isIrreducible hd.isUnitary m
  have hπ' := P.hasGlobalCharacter_normalizedInduction δ' ν' hI hd'.isIrreducible hd'.isUnitary m
  have hu := P.isUnitary_normalizedInduction δ ν hI hd.isUnitary hν
  have hu' := P.isUnitary_normalizedInduction δ' ν' hI hd'.isUnitary hν'
  obtain ⟨n, τ, ht⟩ := P.exists_isOrthogonalSumOf_normalizedInduction δ ν hI
    hd.isIrreducible hd.isUnitary hν
  obtain ⟨n', τ', ht'⟩ := P.exists_isOrthogonalSumOf_normalizedInduction δ' ν' hI
    hd'.isIrreducible hd'.isUnitary hν'
  have hτ := hasGlobalCharacter_of_summand hI m ht hu
  have hτ' := hasGlobalCharacter_of_summand hI m ht' hu'
  have hsum : HasGlobalCharacterSum R m (P.normalizedInduction δ' ν') τ := by
    intro f
    refine Eq.trans ?_ (ht.hasGlobalCharacterSum hπ hτ f)
    refine (character_induction P hR hs h₀ hd' hΘ' μ hπ' f).trans ?_
    rw [← inducedCharacter_eq_of_conj P h₀ hc w hw]
    exact (character_induction P hR hs h₀ hd hΘ μ hπ f).symm
  refine equiv_of_common_sum ht (ht'.of_hasGlobalCharacterSum hu' hπ' hτ' hτ ?_ ?_ hsum)
  · obtain ⟨j, hj, _, _⟩ := ht
    exact fun a => HilbertRepresentation.isUnitary_of_isometricEmbedding (j a) (hj a).2 hu
  · obtain ⟨_, hj, _, _⟩ := ht
    exact fun a => (hj a).1

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
