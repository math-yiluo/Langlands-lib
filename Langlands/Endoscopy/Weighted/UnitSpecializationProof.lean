import Langlands.Endoscopy.Weighted.UnitSpecialization
import Langlands.Endoscopy.Weighted.EquisingularSlicesProof
import Langlands.Endoscopy.Weighted.LeviRegroupingProof

/-! # Specialization from the starting split center to a Levi center: proofs -/

noncomputable section
open Filter Topology Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s e

section Torus

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

theorem continuous_eval (α : I → ℤ) : Continuous (eval (F := F) α) := by
  unfold eval
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (α i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem eval_mul (α : I → ℤ) (a b : Torus F I) : eval α (a * b) = eval α a * eval α b := by
  simp [eval, mul_zpow, Finset.prod_mul_distrib]

/-- Separation of constants forces generic points arbitrarily close to one. -/
theorem one_mem_closure_positions {S : Finset (I → ℤ)} (hS : SeparatesConstants F S) :
    (1 : Torus F I) ∈ closure (positions F S) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  by_contra hne
  have h : GenericEq S (fun _ : Torus F I => (1 : ℂ)) 0 := by
    filter_upwards [hU] with a ha hpos
    exact (hne ⟨a, ha, hpos⟩).elim
  exact one_ne_zero (hS 1 0 (Submodule.zero_mem _) h)

/-- Translate generic points near one by an arbitrary point. -/
theorem dense_positions {S : Finset (I → ℤ)} (hS : SeparatesConstants F S) :
    Dense (positions F S) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have ht : Tendsto (fun a : Torus F I => x * a) (𝓝 1) (𝓝 x) := by
    exact (show Continuous fun a : Torus F I => x * a from
      continuous_const.mul continuous_id).tendsto' 1 x (mul_one x)
  have hV : ∀ᶠ a in 𝓝 (1 : Torus F I),
      x * a ∈ U ∧ ∀ α ∈ S, eval α x ≠ 1 → eval α (x * a) ≠ 1 := by
    refine (ht.eventually_mem hU).and ?_
    rw [Filter.eventually_all_finset]
    intro α _
    by_cases h : eval α x = 1
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ht.eventually ((continuous_eval α).continuousAt.eventually_ne h)).mono
        fun _ ha _ => ha
  obtain ⟨a, ⟨hxa, hne⟩, hpos⟩ := mem_closure_iff_nhds.mp (one_mem_closure_positions hS) _ hV
  refine ⟨x * a, hxa, fun α hα => ?_⟩
  by_cases h : eval α x = 1
  · rw [eval_mul, h, one_mul]
    exact hpos α hα
  · exact hne α hα h

theorem nhdsWithin_positions_neBot {S : Finset (I → ℤ)} (hS : SeparatesConstants F S)
    (x : Torus F I) : (𝓝[positions F S] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (dense_positions hS x)

end Torus

/-- Density, and the transfer of a generic limit through a continuous homomorphism
along which the values are eventually attained near the image. -/
theorem specializeLimit : SpecializeLimitStatement.{r} := by
  intro F _ _ _ _ I J _ _ S S' hS
  refine ⟨dense_positions hS, fun t ht f g z hf hfg => ?_⟩
  rw [Filter.tendsto_def]
  intro N hN
  obtain ⟨U, hUo, h1U, hU⟩ := mem_nhdsWithin.mp (hf hN)
  have htU : ∀ᶠ b in 𝓝[positions F S'] 1, t b ∈ U := by
    apply nhdsWithin_le_nhds
    have h1 := ht.continuousAt (x := 1)
    rw [ContinuousAt, map_one] at h1
    exact h1 (hUo.mem_nhds h1U)
  filter_upwards [hfg, htU] with b hb hbU
  have := nhdsWithin_positions_neBot hS (t b)
  have hbU' : ∀ᶠ a in 𝓝[positions F S] (t b), a ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hbU)
  obtain ⟨a, ha, haU, hapos⟩ := (hb.and (hbU'.and eventually_mem_nhdsWithin)).exists
  show g b ∈ N
  rw [← ha]
  exact hU ⟨haU, hapos⟩

section Abs

variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The residue-normalized absolute value is locally constant away from zero. -/
theorem residueNormalizedAbsoluteValue_eventually_eq {x : F} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, residueNormalizedAbsoluteValue F y = residueNormalizedAbsoluteValue F x := by
  obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
  have h := @tendsto_iff_dist_tendsto_zero F F m.toPseudoMetricSpace id (𝓝 x) x
  rw [ht] at h
  simp only [hd, id] at h
  have hna : IsNonarchimedean (residueNormalizedAbsoluteValue F) :=
    residueNormalizedAbsoluteValue_add_le_max F
  filter_upwards [(h.mp tendsto_id).eventually
    (gt_mem_nhds ((residueNormalizedAbsoluteValue F).pos hx))] with y hy
  simpa using hna.add_eq_left_of_lt (residueNormalizedAbsoluteValue F).map_neg hy

end Abs

/-- Each factor of a root basis monomial is locally constant where the root
avoids `±1`. -/
theorem basisLocallyConstant : BasisLocallyConstantStatement.{r} := by
  intro F _ _ _ _ I _ S c x hx
  have hfac : ∀ (α : I → ℤ), α ∈ S → ∀ᶠ a in 𝓝 x,
      residueNormalizedAbsoluteValue F ((eval α a : F) - (eval α a : F)⁻¹) =
        residueNormalizedAbsoluteValue F ((eval α x : F) - (eval α x : F)⁻¹) := by
    intro α hα
    have hne : ((eval α x : F) - (eval α x : F)⁻¹) ≠ 0 := by
      intro h0
      apply hx α hα
      ext
      rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp h0
    have hcont : Continuous fun a : Torus F I => (eval α a : F) - (eval α a : F)⁻¹ := by
      simp_rw [← Units.val_inv_eq_inv_val]
      exact (Units.continuous_val.comp (continuous_eval α)).sub
        (Units.continuous_val.comp (continuous_eval α).inv)
    exact hcont.continuousAt.eventually (residueNormalizedAbsoluteValue_eventually_eq hne)
  have hm : ∀ k, ∀ᶠ a in 𝓝 x, monomial (c.roots k) a = monomial (c.roots k) x := by
    intro k
    filter_upwards [eventually_all.mpr fun i => hfac _ ((c.permitted k).1 i)] with a ha
    simp only [monomial, ha]
  filter_upwards [eventually_all.mpr hm] with a ha
  simp [BasisSum.value, ha]

/-- One finite sum of Levi tests computes the form on all nearby fibers. -/
theorem slicedValue : SlicedValueStatement.{u,v,r,s,e} := by
  intro A R X _ γ x ⟨Y, _, _, _, _, p, O, D, y, hD, hy, hgeo, hloc⟩
  obtain ⟨P, hP⟩ := equisingularTest.{u,v,s,e} A Y p R O D (y x) hD
  have hP' : ∀ᶠ a in 𝓝 x, ∀ τ ∈ geometricAt A (classFilter p (y a)),
      R.r τ = τ (D.ratio (y x) • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out)) :=
    (hy.eventually hP).mono fun _ ha => ha.2
  have hx := (hP'.and hgeo).self_of_nhds
  filter_upwards [hP', hgeo, hloc (D.ratio (y x) • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out))]
    with a ha hga hla
  rw [ha _ hga, hla, hx.1 _ hx.2]

namespace WeightedDescent

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {A : Tests.{u,v}}
  {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : WeightedDescent A S} [SemilatticeSup W.diagram.Ambient]
  [OrderBot W.diagram.Ambient] [Fintype W.diagram.Ambient]

omit [Fintype W.diagram.Ambient] in
theorem coeff_bot (γ : Dist A) (a : Torus F I) : W.coeff γ a ⊥ = 1 := by
  simp [WeightedDescent.coeff]

omit [Fintype W.diagram.Ambient] in
theorem coeff_of_ne_bot (γ : Dist A) (a : Torus F I) {B : W.diagram.Ambient} (h : B ≠ ⊥) :
    W.coeff γ a B = (W.coefficient γ B).value a := by
  simp [WeightedDescent.coeff, h]

variable (P : W.FlatData.{u,v,e})

/-- The row at `T` of the regrouped sum is the deformation sum at `T`. -/
theorem FlatData.sum_bottom (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (T : W.diagram.Ambient) (a : Torus F I) :
    ∑ B with B ≤ T, W.coeff γ a B * (P.J B T).r (W.induce B (shift a γ)) =
      W.deformation shift γ T a := by
  set g : W.diagram.Ambient → ℂ := fun B => W.coeff γ a B * (P.J B T).r (W.induce B (shift a γ))
    with hg
  have hsplit : (Finset.univ.filter fun B => B ≤ T) =
      insert ⊥ (Finset.univ.filter fun B => ⊥ < B ∧ B ≤ T) := by
    ext B
    rcases eq_or_ne B ⊥ with rfl | hB
    · simp
    · simp [bot_lt_iff_ne_bot, hB]
  change ∑ B ∈ Finset.univ.filter fun B => B ≤ T, g B = _
  rw [hsplit, Finset.sum_insert (by simp)]
  rw [Finset.sum_subtype (p := fun B => ⊥ < B ∧ B ≤ T)
      (Finset.univ.filter fun B => ⊥ < B ∧ B ≤ T) (by simp) g,
    ← Equiv.sum_comp (P.terms T) (fun x => g x.val)]
  simp only [← P.larger T]
  rw [WeightedDescent.deformation]
  congr 1
  · rw [hg]
    simp only [coeff_bot, one_mul]
    exact P.bottom T (shift a γ)
  · refine Finset.sum_congr rfl fun l _ => ?_
    have hne : W.diagram.larger T l ≠ ⊥ := by
      rw [P.larger T l]
      exact (P.terms T l).property.1.ne'
    rw [hg]
    simp only
    rw [coeff_of_ne_bot γ a hne, P.forms T l]

/-- Equisingular descent on the contributing rows regroups the partial sum
into the deformation sums. -/
theorem FlatData.partialSum_eq (hD : DescentSumStatement.{0,e})
    (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A) (H L : W.diagram.Ambient)
    (a : Torus F I)
    (h : ∀ R B, R ≤ H → P.D.d R L B ≠ 0 →
      (P.J R H).r (W.induce R (shift a γ)) =
        ∑ T, (P.D.dFrom B H R T : ℂ) * (P.J B T).r (W.induce B (shift a γ))) :
    P.partialSum shift γ H L a = ∑ T, (P.D.d H L T : ℂ) * W.deformation shift γ T a := by
  rw [FlatData.partialSum, hD W.diagram.Ambient P.E P.D P.joins H L (W.coeff γ a)
    (fun R => (P.J R H).r (W.induce R (shift a γ)))
    (fun B T => (P.J B T).r (W.induce B (shift a γ))) h]
  exact Finset.sum_congr rfl fun T _ => by rw [P.sum_bottom]

omit [Fintype I] in
theorem FlatData.inducedCoefficient_eq_zero {L R : W.diagram.Ambient} (h : ¬L ≤ R)
    (c : W.diagram.Ambient → ℂ) : P.D.inducedCoefficient L R c = 0 :=
  Finset.sum_eq_zero fun B _ => by simp [LeviSpaces.d, h]

/-- Near a point where the slices and root avoidance hold, the partial sum is
constant. -/
theorem FlatData.partialSum_eventually_eq (shift : Torus F I → Module.End ℂ (Dist A))
    (γ : Dist A) (H L : W.diagram.Ambient) (x : Torus F I)
    (hs : ∀ R, L ≤ R → R ≤ H →
      SlicedFamily.{u,v,r,s,e} (P.J R H) (fun a => W.induce R (shift a γ)) x)
    (hr : ∀ R, L ≤ R → R ≤ H → ∀ B, P.D.d R L B ≠ 0 → B ≠ ⊥ →
      ∀ α ∈ W.diagram.roots B, eval α x ≠ (eval α x)⁻¹) :
    ∀ᶠ a in 𝓝 x, P.partialSum shift γ H L a = P.partialSum shift γ H L x := by
  have hterm : ∀ R B, ∀ᶠ a in 𝓝 x, R ≤ H → P.D.d R L B ≠ 0 →
      W.coeff γ a B = W.coeff γ x B ∧
        (P.J R H).r (W.induce R (shift a γ)) = (P.J R H).r (W.induce R (shift x γ)) := by
    intro R B
    by_cases hRH : R ≤ H
    swap
    · exact Eventually.of_forall fun _ h => (hRH h).elim
    by_cases hd : P.D.d R L B = 0
    · exact Eventually.of_forall fun _ _ h => (h hd).elim
    have hLR : L ≤ R := by
      by_contra hc
      exact hd (by simp [LeviSpaces.d, hc])
    have hf := slicedValue.{u,v,r,s,e} _ (P.J R H) _ _ x (hs R hLR hRH)
    have hc : ∀ᶠ a in 𝓝 x, W.coeff γ a B = W.coeff γ x B := by
      by_cases hB : B = ⊥
      · exact Eventually.of_forall fun a => by rw [hB, coeff_bot, coeff_bot]
      · filter_upwards [basisLocallyConstant.{r} F I _ (W.coefficient γ B) x
          (hr R hLR hRH B hd hB)] with a ha
        rw [coeff_of_ne_bot γ a hB, coeff_of_ne_bot γ x hB, ha]
    filter_upwards [hc, hf] with a h1 h2 _ _
    exact ⟨h1, h2⟩
  filter_upwards [eventually_all.mpr fun R => eventually_all.mpr fun B => hterm R B] with a ha
  unfold FlatData.partialSum LeviSpaces.inducedCoefficient
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Finset.mem_filter] at hR
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hd : P.D.d R L B = 0
  · simp [hd]
  · obtain ⟨h1, h2⟩ := ha R B hR.2 hd
    rw [h1, h2]

/-- On the second center the partial sum is the combination of the deformations
based at `L` on the induced generators. -/
theorem FlatData.partialSum_comp_eq (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (H L : W.diagram.Ambient) (Q : InducedFamily (W := W) shift γ L) (b : Torus F Q.K) :
    P.partialSum shift γ H L (Q.t b) = ∑ i, Q.scalar i *
      ∑ R with L ≤ R ∧ R ≤ H, P.D.inducedCoefficient L R (W.coeff γ (Q.t b)) *
        (P.J R H).r (Q.up R (Q.translate b (Q.η i))) := by
  unfold FlatData.partialSum
  have hsub : (Finset.univ.filter fun R => L ≤ R ∧ R ≤ H) ⊆
      Finset.univ.filter fun R => R ≤ H := by
    intro R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.right
  rw [← Finset.sum_subset hsub fun R hR hR' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hR hR'
    rw [P.inducedCoefficient_eq_zero (fun h => hR' h hR), zero_mul]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R hR => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
  rw [Q.transit R hR.1 b, Q.induction, map_sum, map_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul]
  ring

/-- The defining limits on the induced generators give the second limit. -/
theorem FlatData.tendsto_partialSum_comp (shift : Torus F I → Module.End ℂ (Dist A))
    (γ : Dist A) (H L : W.diagram.Ambient) (Q : InducedFamily (W := W) shift γ L)
    (hlim : ∀ i, Tendsto (fun b => ∑ R with L ≤ R ∧ R ≤ H,
        P.D.inducedCoefficient L R (W.coeff γ (Q.t b)) *
          (P.J R H).r (Q.up R (Q.translate b (Q.η i))))
      (𝓝[positions F Q.roots] 1) (𝓝 ((P.J L H).r (Q.η i)))) :
    Tendsto (fun b => P.partialSum shift γ H L (Q.t b)) (𝓝[positions F Q.roots] 1)
      (𝓝 ((P.J L H).r (W.induce L γ))) := by
  simp_rw [P.partialSum_comp_eq shift γ H L Q]
  rw [Q.induction, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => (hlim i).const_mul (Q.scalar i)

end WeightedDescent

/-- The induced descent clause, from the regrouping of the deformation sums. -/
theorem inducedDescent_of_descentSum (hD : DescentSumStatement.{0,e}) :
    InducedDescentStatement.{u,v,r,s,e} := by
  intro F _ _ _ _ I _ S hS A W _ _ _ P shift hdef hspec
  have key : ∀ γ ∈ W.generators, ∀ H l,
      Tendsto (P.partialSum shift γ H (W.diagram.larger H l)) (𝓝[positions F S] 1)
        (𝓝 ((W.inducedForm H l).r (W.induce (W.diagram.larger H l) γ))) ∧
      (W.inducedForm H l).r (W.induce (W.diagram.larger H l) γ) =
        ∑ T, (P.D.d H (W.diagram.larger H l) T : ℂ) * (W.form T).r γ := by
    intro γ hγ H l
    rw [← P.forms H l]
    set L := W.diagram.larger H l
    obtain ⟨h1, Q, h2, h3⟩ := hspec γ hγ H l
    have hlim1 : Tendsto (P.partialSum shift γ H L) (𝓝[positions F S] 1)
        (𝓝 (∑ T, (P.D.d H L T : ℂ) * (W.form T).r γ)) := by
      have ht : Tendsto (fun a => ∑ T, (P.D.d H L T : ℂ) * W.deformation shift γ T a)
          (𝓝[positions F S] 1) (𝓝 (∑ T, (P.D.d H L T : ℂ) * (W.form T).r γ)) :=
        tendsto_finsetSum _ fun T _ => (hdef γ hγ T).const_mul _
      refine ht.congr' ?_
      filter_upwards [h1] with a ha
      exact (P.partialSum_eq hD shift γ H L a fun R B hR hd => ha R B hR hd).symm
    have hlim2 := P.tendsto_partialSum_comp shift γ H L Q h3
    have hlim1' : Tendsto (fun b => P.partialSum shift γ H L (Q.t b))
        (𝓝[positions F Q.roots] 1) (𝓝 (∑ T, (P.D.d H L T : ℂ) * (W.form T).r γ)) := by
      refine (specializeLimit.{r} F I Q.K S Q.roots hS).2 Q.t Q.cont _ _ _ hlim1 ?_
      filter_upwards [h2] with b hb
      exact nhdsWithin_le_nhds (P.partialSum_eventually_eq shift γ H L (Q.t b)
        (fun R h h' => (hb R h h').1) (fun R h h' => (hb R h h').2))
    have := nhdsWithin_positions_neBot Q.separates (1 : Torus F Q.K)
    have heq := tendsto_nhds_unique hlim2 hlim1'
    refine ⟨?_, heq⟩
    rw [heq]
    exact hlim1
  refine ⟨fun γ hγ H l => (key γ hγ H l).1, ?_⟩
  intro γ hγ h l
  let g : Dist A →ₗ[ℂ] ℂ := ∑ j : W.diagram.Partner h l, (W.diagram.d h l j : ℂ) •
    (W.form (W.diagram.partner h l j)).r
  have hg : ∀ γ', g γ' = ∑ j : W.diagram.Partner h l, (W.diagram.d h l j : ℂ) *
      (W.form (W.diagram.partner h l j)).r γ' := fun γ' => by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hlin : Set.EqOn ((W.inducedForm h l).r ∘ₗ W.induce (W.diagram.larger h l)) g
      W.generators := by
    intro γ' hγ'
    rw [LinearMap.comp_apply, hg]
    rw [(key γ' hγ' h l).2]
    simp_rw [P.determinant h l, P.partner h l]
    rw [Equiv.sum_comp (P.partners h l) (fun T =>
      (P.D.d h (W.diagram.larger h l) T.val : ℂ) * (W.form T.val).r γ'),
      ← Finset.sum_subtype (p := fun T => P.D.d h (W.diagram.larger h l) T ≠ 0)
        (Finset.univ.filter fun T => P.D.d h (W.diagram.larger h l) T ≠ 0)
        (by simp) (fun T => (P.D.d h (W.diagram.larger h l) T : ℂ) * (W.form T).r γ')]
    refine (Finset.sum_filter_of_ne (p := fun T => P.D.d h (W.diagram.larger h l) T ≠ 0)
      fun T _ hT hd => hT ?_).symm
    simp [hd]
  have := LinearMap.eqOn_span' hlin hγ
  rwa [LinearMap.comp_apply, hg] at this

/-- The two-center specialization of the weighted unit: limit transfer, local
constancy, slicing and induced descent. -/
theorem unitSpecialization : UnitSpecializationStatement.{u,v,r,s,e} :=
  ⟨specializeLimit, basisLocallyConstant, slicedValue,
    inducedDescent_of_descentSum Langlands.Endoscopy.Weighted.descentSum.{0,e}⟩

end Langlands.Endoscopy.Weighted.Unramified
