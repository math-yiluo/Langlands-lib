import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Stabilization.Local.Weighted.Expansions.LeviGerm
import Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestrictionProof
import Langlands.Stabilization.Local.Weighted.Expansions.RationalRhoLawsProof

/-! # Restricting the logarithmic class spaces along a Levi inclusion

The theorem `leviGerm` proves `LeviGermStatement`: restriction of functions
along the torus homomorphism `torusMap D.M` induces linear maps on the
almost everywhere germs at one which carry each class space `U` of the
lower roots of a Levi space onto the class space of the restricted roots,
both for integral roots and for roots with a common denominator. -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v
namespace LeviRootRestriction

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]

omit [CharZero F] in
private lemma cont_char (β : K → ℤ) : Continuous (fun a : Torus F K => (eval β a : F)) :=
  Units.continuous_val.comp (continuous_finsetProd _ fun k _ => (continuous_apply k).zpow _)

omit [CharZero F] in
/-- An element of the logarithmic span is continuous at every point where no
character of `S` takes the value `1` or `-1`. -/
private lemma cont_logs {S : Finset (K → ℤ)} {f : Torus F K → ℂ} (hf : f ∈ logSpan F S)
    {a : Torus F K} (h₁ : ∀ β ∈ S, eval β a ≠ 1) (h₂ : ∀ β ∈ S, (eval β a : F) ≠ -1) :
    ContinuousAt f a := by
  unfold logSpan at hf
  induction hf using Submodule.span_induction with
  | zero => exact continuousAt_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul _ _ _ hu => exact continuousAt_const.smul hu
  | mem f hf =>
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨n, _, β, hβ, rfl⟩
    · exact continuousAt_const
    apply tendsto_finsetProd
    intro i _
    have ht := (cont_char (F := F) (β i)).continuousAt (x := a)
    have hn := (eval (β i) a).ne_zero
    have hd : (eval (β i) a : F) - (eval (β i) a : F)⁻¹ ≠ 0 := by
      intro he
      have hs : (eval (β i) a : F) ^ 2 = 1 := by
        rw [sq, ← inv_mul_cancel₀ hn, ← sub_eq_zero.mp he]
      exact (sq_eq_one_iff.mp hs).elim (fun e => h₁ _ (hβ.1 i) (Units.ext e)) (h₂ _ (hβ.1 i))
    exact Complex.continuous_ofReal.continuousAt.comp
      (((Langlands.Plancherel.continuous_residueNormalizedAbsoluteValue F).continuousAt.comp
        (ht.sub (ht.inv₀ hn))).log
        ((residueNormalizedAbsoluteValue F).pos hd).ne')

/-- A representative in the logarithmic span whose germ vanishes almost
everywhere near one vanishes near one at every point off the root walls. -/
lemma generic_zero {S : Finset (K → ℤ)} {f : Torus F K → ℂ} (hf : f ∈ logSpan F S)
    (hz : germ F K f = 0) : GenericEq S f 0 := by
  let := borel (Torus F K)
  let : BorelSpace (Torus F K) := ⟨rfl⟩
  let μ := Measure.haar (G := Torus F K)
  rw [← map_zero (germ F K)] at hz
  have hev : {x | f x = 0} ∈ 𝓝 1 ⊓ ae μ := Germ.coe_eq.mp hz
  obtain ⟨U, hu, V, hv, he⟩ := Filter.mem_inf_iff.mp hev
  have havoid : ∀ᶠ a in 𝓝 (1 : Torus F K), ∀ β ∈ S, (eval β a : F) ≠ -1 := by
    refine (eventually_all_finset S).mpr fun β _ =>
      (cont_char β).continuousAt.eventually (eventually_ne_nhds ?_)
    simp [eval]
    norm_num
  filter_upwards [eventually_eventually_nhds.mpr hu, havoid] with a ha hn hg
  change f a = 0
  by_contra h
  have hbad : Vᶜ ∈ 𝓝 a := by
    filter_upwards [ha, (cont_logs hf hg hn).eventually (eventually_ne_nhds h)] with x hx hne hxv
    exact hne (show x ∈ {x | f x = 0} by rw [he]; exact ⟨hx, hxv⟩)
  exact (Measure.measure_pos_of_mem_nhds μ hbad).ne' (ae_iff.mp hv)

/-- For roots `S` not containing zero, a representative in the logarithmic span
that vanishes near one off the root walls has zero almost everywhere germ.
This is `germUniqueness` for the coordinate radius. -/
lemma zero_of_generic {S : Finset (I → ℤ)} (hS : 0 ∉ S)
    {f : Torus F I → ℂ} (hf : f ∈ logSpan F S) (hz : GenericEq S f 0) : germ F I f = 0 := by
  have hd := (radialUniqueness F I).1
  apply germUniqueness F I S hS coordinateRadius hd ⟨1, one_pos, by simp⟩ f ⟨f, hf, rfl⟩
  refine ⟨1, one_pos, fun c hc => ⟨1, one_pos, ?_⟩⟩
  filter_upwards [hz] with a ha hdom
  have hgen : ∀ α ∈ S, eval α a ≠ 1 := by
    intro α hα h
    have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hd.1 a)) (hdom α hα)
    simp [h] at hpos
  simpa [ha hgen] using hd.1 a

omit [CharZero F] [Fintype K] in
private lemma near_map (M : K → I → ℤ) : Tendsto (torusMap (F := F) M) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (torusMap (F := F) M) := by
    apply continuous_pi
    intro k
    change Continuous (fun a : Torus F I => ∏ i, a i ^ M k i)
    fun_prop
  simpa using hc.tendsto 1

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : LeviRootRestriction E I K) {L : Submodule ℝ E}

omit [CharZero F] in
/-- A logarithmic product restricts to the product of the restricted roots. -/
lemma restrict_monomial {n : ℕ} (β : Fin n → K → ℤ) :
    monomial (F := F) β ∘ torusMap D.M = monomial (integralPull D.M ∘ β) := by
  ext a
  simp only [Function.comp_apply, monomial, eval_torusMap]
  rfl

/-- The restrictions of the lower roots of `L`, the set `T` of the statement. -/
def imageRoots (L : Submodule ℝ E) := (D.lower L).image (integralPull D.M)

/-- Restriction sends a permitted list of lower roots to a permitted list of
image roots. -/
lemma restrict_permitted (hL : L ∈ D.levis) {n : ℕ} {β : Fin n → K → ℤ}
    (h : Permitted (D.lower L) β) : Permitted (D.imageRoots L) (integralPull D.M ∘ β) :=
  ⟨fun i => Finset.mem_image_of_mem _ (h.1 i), (D.permitted hL h).2⟩

omit [CharZero F] in
/-- Restriction maps the logarithmic span of the lower roots into the
logarithmic span of the image roots. -/
lemma restrict_logs (hL : L ∈ D.levis) {f : Torus F K → ℂ} (hf : f ∈ logSpan F (D.lower L)) :
    f ∘ torusMap D.M ∈ logSpan F (D.imageRoots L) := by
  unfold logSpan at *
  induction hf using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul c _ _ hu => exact Submodule.smul_mem _ c hu
  | mem f hf =>
    apply Submodule.subset_span
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨n, hn, β, hβ, rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨n, hn, _, D.restrict_permitted hL hβ, D.restrict_monomial β⟩

/-- The restriction of a representative with zero germ has zero germ. -/
lemma restrict_zero (hL : L ∈ D.levis) {f : Torus F K → ℂ} (hf : f ∈ logSpan F (D.lower L))
    (hz : germ F K f = 0) : germ F I (f ∘ torusMap D.M) = 0 := by
  have hS : 0 ∉ D.imageRoots L := by
    intro h
    obtain ⟨β, hb, he⟩ := Finset.mem_image.mp h
    have e := D.inj_lattice hL (Submodule.subset_span hb) (Submodule.zero_mem _)
      (he.trans (map_zero _).symm)
    exact D.nonzero (e ▸ (Finset.mem_filter.mp hb).1)
  apply zero_of_generic hS (D.restrict_logs hL hf)
  filter_upwards [(near_map D.M).eventually (generic_zero hf hz)] with a ha hg
  apply ha
  intro β hb
  rw [eval_torusMap]
  exact hg (integralPull D.M β) (Finset.mem_image_of_mem _ hb)

/-- A linear map of germ spaces that is restriction on the logarithmic span. -/
lemma exists_restrict (hL : L ∈ D.levis) :
    ∃ Q : Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ,
      ∀ f ∈ logSpan F (D.lower L), Q (germ F K f) = germ F I (f ∘ torusMap D.M) := by
  let V := logSpan F (D.lower L)
  let f := (germ F K).comp V.subtype
  let c : V →ₗ[ℂ] (Torus F I → ℂ) :=
    { toFun := fun v => (v.val ∘ torusMap D.M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g := (germ F I).comp c
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun v hv => D.restrict_zero hL v.prop hv
  obtain ⟨Q, hQ⟩ := (((LinearMap.ker f).liftQ g hk).comp
    f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨Q, fun x hx => ?_⟩
  let v : V := ⟨x, hx⟩
  have eq := LinearMap.congr_fun hQ ⟨f v, LinearMap.mem_range_self _ v⟩
  change Q (f v) = (LinearMap.ker f).liftQ g hk
    (f.quotKerEquivRange.symm ⟨f v, LinearMap.mem_range_self _ v⟩) at eq
  rw [f.quotKerEquivRange_symm_apply_image] at eq
  exact eq

omit [CharZero F] in
/-- The representatives of a class space lie in the logarithmic span. -/
lemma representatives_logs (S : Finset (K → ℤ)) (n : ℕ) (J : Submodule ℤ (K → ℤ)) :
    representatives F S n J ≤ logSpan F S := by
  apply Submodule.span_mono
  rintro _ ⟨β, hβ, -, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    ext a
    simp [monomial]
  · exact Set.mem_insert_of_mem _ ⟨n, hn, β, hβ, rfl⟩

/-- A permitted list of image roots whose lattice is the image of a lower class
`J` lifts to a permitted list of lower roots with lattice `J`. -/
lemma lift_permitted (hL : L ∈ D.levis) {J} (hJ : J ∈ classes (D.lower L) D.n)
    {α : Fin D.n → I → ℤ} (hα : Permitted (D.imageRoots L) α)
    (he : lattice α = J.map (integralPull D.M)) :
    ∃ β : Fin D.n → K → ℤ, Permitted (D.lower L) β ∧ lattice β = J ∧
      integralPull D.M ∘ β = α := by
  choose β hb e using fun i => Finset.mem_image.mp (hα.1 i)
  have eβ : integralPull D.M ∘ β = α := funext e
  have hβ : Permitted (D.lower L) β := by
    refine ⟨hb, LinearIndependent.of_comp (pullReal D.M) ?_⟩
    have ec : pullReal D.M ∘ (fun i j => (β i j : ℝ)) = (fun i j => (α i j : ℝ)) := by
      ext i j
      rw [← e i]
      simp [pullReal, integralPull, pullChar]
    rw [ec]
    exact hα.2
  refine ⟨β, hβ, ?_, eβ⟩
  apply Finset.card_le_one.mp (D.above_card hL (J.map (integralPull D.M))) _ ?_ _
    (Finset.mem_filter.mpr ⟨hJ, rfl⟩)
  refine Finset.mem_filter.mpr ⟨mem_classes.mpr ⟨β, hβ, rfl⟩, ?_⟩
  rw [← he, ← eβ, lattice, lattice, Submodule.map_span, Set.range_comp]

omit [CharZero F] in
/-- A map that is restriction on the logarithmic span carries the class space of
a lower class `J` onto the class space of the image roots and `J.map r`. -/
lemma restrict_U (hL : L ∈ D.levis)
    {Q : Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ}
    (hQ : ∀ f ∈ logSpan F (D.lower L), Q (germ F K f) = germ F I (f ∘ torusMap D.M))
    {J} (hJ : J ∈ classes (D.lower L) D.n) :
    (U F (D.lower L) D.n J).map Q = U F (D.imageRoots L) D.n (J.map (integralPull D.M)) := by
  unfold U representatives
  rw [← Submodule.map_comp, Submodule.map_span, Submodule.map_span]
  congr 1
  have hm (β : Fin D.n → K → ℤ) (hβ : Permitted (D.lower L) β) (he : lattice β = J) :
      (Q.comp (germ F K)) (monomial β) = germ F I (monomial (integralPull D.M ∘ β)) := by
    rw [LinearMap.comp_apply, hQ _ (representatives_logs _ D.n J
      (Submodule.subset_span ⟨β, hβ, he, rfl⟩)), D.restrict_monomial]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨β, hβ, he, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, D.restrict_permitted hL hβ, ?_, rfl⟩, (hm β hβ he).symm⟩
    rw [← he, lattice, lattice, Submodule.map_span, Set.range_comp]
  · rintro _ ⟨_, ⟨α, hα, he, rfl⟩, rfl⟩
    obtain ⟨β, hβ, hj, rfl⟩ := D.lift_permitted hL hJ hα he
    exact ⟨_, ⟨β, hβ, hj, rfl⟩, hm β hβ hj⟩

/-- Near one, the restricted integral class sum agrees with the restricted
rational class sum composed with the `N`th power map. -/
private lemma scaled_sum (N : ℕ) (hN : 0 < N) (S : Finset (K → ℤ)) (n : ℕ) (J b) :
    germ F I (classSum F S n J b ∘ torusMap D.M) =
      germ F I (fun t => (rationalClassSum F N S n J b ∘ torusMap D.M) (t ^ N)) := by
  have heval := (powerChart F K N hN).2.2.2.1
  apply Germ.coe_eq.mpr
  apply mem_inf_of_left
  filter_upwards [(eventually_all_finset (basesIn S n J)).mpr (fun B _ =>
    (eventually_all_finset B).mpr (fun β _ => (near_map D.M).eventually (heval β)))] with t ht
  simp only [Function.comp_apply, map_pow, classSum, rationalClassSum, Finset.sum_apply,
    Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro B hB
  apply congrArg ((b B : ℂ) • ·)
  unfold basisProduct
  apply Finset.prod_congr rfl
  intro β hβ
  unfold rationalLog rationalBase rootBase
  rw [ht B hB β hβ]

end LeviRootRestriction

open LeviRootRestriction

/-- Restriction along `torusMap D.M` carries each class space of the lower
roots of `L` onto the class space of the image roots, for integral roots and
for roots with common denominator `N`. MW vol. 1, II.3.10, pp. 297 and 299. -/
theorem leviGerm : LeviGermStatement.{u,v} := by
  intro E _ _ _ I K _ _ D L hL F _ _ _ _ _ N hN
  obtain ⟨Q, hQ⟩ := D.exists_restrict (F := F) hL
  obtain ⟨eK, _, hK⟩ := rationalSpaceLaws F K N hN
  obtain ⟨eI, heI, hI⟩ := rationalSpaceLaws F I N hN
  let R := eI.symm.toLinearMap ∘ₗ Q ∘ₗ eK.toLinearMap
  have comm : eI.toLinearMap ∘ₗ R = Q ∘ₗ eK.toLinearMap := by
    ext x
    simp [R]
  refine ⟨Q, R, hQ, ?_, ?_⟩
  · intro J b
    apply eI.injective
    rw [heI]
    simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      ((hK (D.lower L) D.n J).2.1 b).2]
    rw [hQ _ (representatives_logs _ _ _ (classSum_mem F _ _ _ _))]
    exact D.scaled_sum N hN _ _ _ _
  · intro J hJ
    have hU := D.restrict_U hL hQ hJ
    have hs : D.imageRoots L ⊆ D.T := by
      intro α hα
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
      exact D.root_mem hL β hβ
    refine ⟨hU, ?_, ?_, rationalU_mono F N hs _ _⟩
    · apply Submodule.map_injective_of_injective (f := eI.toLinearMap) eI.injective
      rw [← Submodule.map_comp, comm, Submodule.map_comp, (hK _ _ _).1, (hI _ _ _).1]
      exact hU
    · apply Submodule.map_mono
      apply Submodule.span_mono
      rintro _ ⟨α, ⟨ha, hi⟩, he, rfl⟩
      exact ⟨α, ⟨fun i => hs (ha i), hi⟩, he, rfl⟩

end Langlands.Stabilization.Local.Weighted.Expansions
