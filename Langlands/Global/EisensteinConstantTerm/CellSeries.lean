import Langlands.Global.EisensteinConstantTerm.Core

/-! # Constant terms of partial Eisenstein series over Bruhat cells

For subgroups `P`, `Q` of `G(F)` with double coset representatives `w_i` of `Q(F) \ G(F) / P(F)`
and a set `D ⊆ G(𝔸)` that meets `G(F)` in the union of the double cosets `Q(F) w_i P(F)` with
`i ∈ S`, the partial series `x ↦ ∑ Φ(γ x)` over the cosets `P(F) γ` with `γ⁻¹ ∈ D` is
`cellSeries p D Φ`. The constant term along a normal subgroup `V` of `Q` of this partial series
is computed exactly as for the full series (`constantTerm_series_eq_of_measurable`): it is the
part `∑_{i ∈ S} ∑_{γ ∈ Q'_i \ Q(F)} R i (γ g)` of the Bruhat expansion
(`constantTerm_cellSeries_eq_of_measurable`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.EisensteinConstantTerm

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints

section Group

variable {H : Type*} [Group H] {Gr P Q V : Subgroup H} {I : Type*} {w : I → H}

/-- The coset decomposition of a sum over `P \ Gr` of a function that is left `P`-invariant on
`Gr`, evaluated at the chosen representatives. -/
theorem tsum_out_eq_tsum_bruhatPoint (hB : BruhatData Gr P Q V w) (Q' : I → Subgroup H)
    (hQ' : ∀ i, Q' i = (Q ⊓ P.map (MulAut.conj (w i)).toMonoidHom) ⊔ V)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {g : H → E}
    (hg : ∀ z ∈ P, ∀ x ∈ Gr, g (z * x) = g x) :
    ∑' c : AmbientCosets Gr P, g ((c.out : Gr) : H) =
      ∑' t : BruhatIndex P Q V Q' w, g (bruhatPoint Q' t) := by
  rw [← (bruhatEquiv hB Q' hQ').tsum_eq]
  congr 1
  funext t
  obtain ⟨π, hπ, h⟩ := exists_out_bruhatClass hB Q' t
  rw [bruhatEquiv_apply, h, hg π hπ _ (bruhatPoint_mem hB Q' t)]

/-- A set which meets `Gr` in a union of double cosets `Q w_i P` is invariant on `Gr` under
left multiplication by `Q` and right multiplication by `P`. -/
theorem mem_cells_mul_iff (hB : ∀ z ∈ Gr, ∃ i, ∃ x ∈ Q, ∃ y ∈ P, z = x * w i * y)
    {D : Set H} {S : Set I}
    (hD : ∀ i, ∀ x ∈ Q, ∀ y ∈ P, (x * w i * y ∈ D ↔ i ∈ S)) {z : H} (hz : z ∈ Gr)
    {δ π : H} (hδ : δ ∈ Q) (hπ : π ∈ P) :
    δ * z * π ∈ D ↔ z ∈ D := by
  obtain ⟨i, x, hx, y, hy, rfl⟩ := hB z hz
  rw [show δ * (x * w i * y) * π = (δ * x) * w i * (y * π) by group,
    hD i _ (Q.mul_mem hδ hx) _ (P.mul_mem hy hπ), hD i x hx y hy]

/-- The point `w_i⁻¹ ν γ` of an index has inverse in a union of double cosets `Q w_j P`
(`j ∈ S`) exactly when `i ∈ S`. -/
theorem bruhatPoint_inv_mem_iff (hB : BruhatData Gr P Q V w) (Q' : I → Subgroup H)
    {D : Set H} {S : Set I} (hD : ∀ i, ∀ x ∈ Q, ∀ y ∈ P, (x * w i * y ∈ D ↔ i ∈ S))
    (t : BruhatIndex P Q V Q' w) :
    (bruhatPoint Q' t)⁻¹ ∈ D ↔ t.1.1 ∈ S := by
  have h := hD t.1.1 _ (Q.mul_mem (Q.inv_mem (t.1.2.out).2) (Q.inv_mem (hB.V_le (t.2.out).2)))
    1 P.one_mem
  rwa [show ((t.1.2.out : Q) : H)⁻¹ * ((t.2.out : V) : H)⁻¹ * w t.1.1 * 1 =
      (bruhatPoint Q' t)⁻¹ by simp only [bruhatPoint]; group] at h

/-- A sum over `P \ Gr`, restricted to the cosets whose representative has inverse in `D`, of
a left `P`-invariant function is invariant under left translation of the argument by `δ ∈ Gr`
when `D` is invariant on `Gr` under `z ↦ δ⁻¹ z π` for `π ∈ P`. -/
theorem tsum_out_indicator_mul_left {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {g : H → E} (hg : ∀ z ∈ P, ∀ x, g (z * x) = g x) {D : Set H} {δ : H} (hδ : δ ∈ Gr)
    (hD : ∀ z ∈ Gr, ∀ π ∈ P, (δ⁻¹ * z * π ∈ D ↔ z ∈ D)) (x : H) :
    ∑' c : AmbientCosets Gr P, D⁻¹.indicator (fun z => g (z * (δ * x))) ((c.out : Gr) : H) =
      ∑' c : AmbientCosets Gr P, D⁻¹.indicator (fun z => g (z * x)) ((c.out : Gr) : H) := by
  conv_rhs => rw [← (ambientRight (P := P) ⟨δ, hδ⟩).tsum_eq]
  congr 1
  funext c
  obtain ⟨π, hπ, h⟩ := exists_out_ambientRight (P := P) ⟨δ, hδ⟩ c
  rw [h]
  have hmem : π * ((c.out : Gr) : H) * ((⟨δ, hδ⟩ : Gr) : H) ∈ D⁻¹ ↔ ((c.out : Gr) : H) ∈ D⁻¹ := by
    rw [Set.mem_inv, Set.mem_inv]
    have : (π * ((c.out : Gr) : H) * ((⟨δ, hδ⟩ : Gr) : H))⁻¹ =
        δ⁻¹ * ((c.out : Gr) : H)⁻¹ * π⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    rw [this]
    exact hD _ (Gr.inv_mem (c.out).2) _ (P.inv_mem hπ)
  by_cases hc : ((c.out : Gr) : H) ∈ D⁻¹
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hmem.mpr hc)]
    have : π * ((c.out : Gr) : H) * ((⟨δ, hδ⟩ : Gr) : H) * x =
        π * (((c.out : Gr) : H) * (δ * x)) := by simp [mul_assoc]
    rw [this, hg π hπ]
  · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt hmem.mp hc)]

end Group

variable {F : Type u} [Field F] [NumberField F]

section Main

variable {G P Q V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left] {p : P ⟶ G}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]

variable (p) in
/-- The partial series `x ↦ ∑ Φ(γ x)` over the cosets `P(F) γ` of `P(F) \ G(F)` whose chosen
representative `γ` satisfies `γ⁻¹ ∈ D`. For `D = Q(F) w P(F)` it is the part of the series
`∑_{γ ∈ P(F) \ G(F)} Φ(γ x)` over the cosets in `P(F) \ P(F) w⁻¹ Q(F)`. -/
def cellSeries (D : Set (AdelicGroupPoints F G)) (Φ : AdelicGroupPoints F G → ℂ)
    (x : AdelicGroupPoints F G) : ℂ :=
  ∑' c : ParabolicRationalCosets F p,
    D⁻¹.indicator (fun z => Φ (z * x)) ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G)

/-- **The constant term of a partial series over Bruhat cells.** In the setting of
`constantTerm_series_eq_of_measurable`, let `D ⊆ G(𝔸)` contain a point `x w_i y`
(`x ∈ Q(F)`, `y ∈ P(F)`) exactly when `i ∈ S`. Then the constant term along `V` of
`cellSeries p D Φ` at `g` is `∑_{i ∈ S} ∑_{c ∈ Q'_i \ Q(F)} R i (γ_c g)`. The predicate
`Int i (γ_c g)` holds for every `i` and `c`, and each inner series is summable. -/
theorem constantTerm_cellSeries_eq_of_measurable {I : Type*} [Fintype I]
    {w : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
    (hw : IsDoubleCosetRepresentatives F q p w)
    (Q' : I → Subgroup (AdelicGroupPoints F G))
    (hQ' : ∀ i, Q' i = (rationalImage F q ⊓ (rationalImage F p).map
      (MulAut.conj (innerAdelicPoint F G (w i))).toMonoidHom) ⊔ rationalImage F (iV ≫ q))
    (hN : (SubgroupFunctor.range iV).IsNormal)
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q)))]
    {Φ : AdelicGroupPoints F G → ℂ} (hΦm : Measurable Φ)
    (hΦP : ∀ z ∈ rationalImage F p, ∀ x, Φ (z * x) = Φ x)
    (g : AdelicGroupPoints F G) (B₀ : ℝ≥0∞) (hB₀ : B₀ ≠ ∞)
    (hS : ∀ v : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)),
      ∑' c : ParabolicRationalCosets F p,
        ‖Φ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) *
          ((v : AdelicGroupPoints F G) * g))‖ₑ ≤ B₀)
    (D : Set (AdelicGroupPoints F G)) (S : Finset I)
    (hD : ∀ i, ∀ x ∈ rationalImage F q, ∀ y ∈ rationalImage F p,
      (x * innerAdelicPoint F G (w i) * y ∈ D ↔ i ∈ S))
    (R : I → AdelicGroupPoints F G → ℂ) (Int : I → AdelicGroupPoints F G → Prop)
    (hB : ∀ i y, ∫⁻ x, ‖Φ ((innerAdelicPoint F G (w i))⁻¹ *
        ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G
          (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) * y)‖ₑ
        ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w i)) < ∞ →
      Int i y ∧ R i y = ∫ x, Φ ((innerAdelicPoint F G (w i))⁻¹ *
        ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G
          (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) * y)
        ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w i))) :
    (∀ i (c : OuterCosets (rationalImage F q) (Q' i)),
      Int i (((c.out : rationalImage F q) : AdelicGroupPoints F G) * g)) ∧
    (∀ i, Summable fun c : OuterCosets (rationalImage F q) (Q' i) =>
      R i (((c.out : rationalImage F q) : AdelicGroupPoints F G) * g)) ∧
    subgroupConstantTerm F (iV ≫ q) (cellSeries p D Φ) g =
      ∑ i ∈ S, ∑' c : OuterCosets (rationalImage F q) (Q' i),
        R i (((c.out : rationalImage F q) : AdelicGroupPoints F G) * g) := by
  classical
  -- the subgroups of `G(𝔸)`
  set Gr := rationalSubgroup F G with hGr
  set Pm := (rationalSubgroup F P).map (map F P G p).toMonoidHom with hPmdef
  have hPm : rationalImage F p = Pm := rationalImage_eq_map p
  set Qr := rationalImage F q with hQr
  set Vr := rationalImage F (iV ≫ q) with hVr
  set wv : I → AdelicGroupPoints F G := fun i => innerAdelicPoint F G (w i) with hwv
  have hBD : BruhatData Gr Pm Qr Vr wv :=
    { P_le := hPm ▸ rationalImage_le_rationalSubgroup p
      Q_le := rationalImage_le_rationalSubgroup q
      V_le := rationalImage_comp_le iV q
      w_mem := fun i => ⟨_, (innerAdelicPoint_eq_rational F G (w i)).symm⟩
      normal := fun _ hg _ hv => conj_mem_rationalImage q iV hN hg hv
      unique := fun z hz => by rw [← hPm]; exact hw z hz }
  have hex : ∀ z ∈ Gr, ∃ i, ∃ x ∈ Qr, ∃ y ∈ Pm, z = x * wv i * y := fun z hz =>
    (hBD.unique z hz).exists
  have hQ'm : ∀ i, Q' i = (Qr ⊓ Pm.map (MulAut.conj (wv i)).toMonoidHom) ⊔ Vr := by
    intro i
    rw [hQ' i, hPm]
  have hΦPm : ∀ z ∈ Pm, ∀ x, Φ (z * x) = Φ x := by
    rw [← hPm]
    exact hΦP
  have hnPm : ∀ z ∈ Pm, ∀ x, ‖Φ (z * x)‖ₑ = ‖Φ x‖ₑ := fun z hz x => by rw [hΦPm z hz x]
  have hDm : ∀ i, ∀ x ∈ Qr, ∀ y ∈ Pm, (x * wv i * y ∈ D ↔ i ∈ (S : Set I)) := by
    rw [← hPm]
    exact hD
  -- countability
  have : Countable Gr := countable_rationalSubgroup_ambient
  have hVG : Vr ≤ Gr := hBD.V_le.trans hBD.Q_le
  have : Countable Vr := (Subgroup.inclusion_injective hVG).countable
  have : Countable Qr := (Subgroup.inclusion_injective hBD.Q_le).countable
  -- the group `V(𝔸)`, its rational points, a fundamental domain and the normalized Haar measure
  set Γ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q)) with hΓdef
  have hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q))
  have : Countable Γ := countable_rationalSubgroup _
  set mV := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range (iV ≫ q))
    with hmVdef
  set s := LeftCosetSpace.fundamentalDomain Γ hΓ with hsdef
  have hsm : MeasurableSet s := LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ
  have hmVs : mV s ≠ ∞ := by
    rw [hmVdef, AdelicSubgroupPoints.normalizedHaarMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (AdelicSubgroupPoints.quotientMassNormalizer_ne_top F G _)
      (haar_fundamentalDomain_ne_top _)
  -- representatives of the inner cosets `Δ_i \ V(F)`, inside `V(𝔸)`
  let ρ' : ∀ i, InnerCosets Pm Vr (wv i) →
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) :=
    fun i ν => ⟨((ν.out : Vr) : AdelicGroupPoints F G),
      rationalImage_le_adelicPoints (iV ≫ q) (ν.out).2⟩
  have hρΓ : ∀ i ν, ρ' i ν ∈ Γ := fun i ν =>
    (mem_rationalSubgroup_range_iff (iV ≫ q) _).mpr (ν.out).2
  have htr : ∀ i (x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))),
      x ∈ stabilizerRationalSubgroup F p (iV ≫ q) (wv i) ↔
        (x : AdelicGroupPoints F G) ∈ bruhatStabilizer Pm Vr (wv i) := by
    intro i x
    rw [mem_stabilizerRationalSubgroup_iff, mem_bruhatStabilizer_iff,
      mem_rationalSubgroup_range_iff, hPm]
  have hρ : ∀ i, ∀ δ ∈ Γ, ∃! ν,
      δ * (ρ' i ν)⁻¹ ∈ stabilizerRationalSubgroup F p (iV ≫ q) (wv i) := by
    intro i δ hδ
    have hδV : (δ : AdelicGroupPoints F G) ∈ Vr := (mem_rationalSubgroup_range_iff _ δ).mp hδ
    obtain ⟨ν, hν, huniq⟩ := RankinSelbergGlobal.Unfolding.existsUnique_cosetRep
      (bruhatStabilizer Pm Vr (wv i)) Vr (δ : AdelicGroupPoints F G) hδV
    refine ⟨ν, (htr i _).mpr hν, fun ν' h' => huniq ν' ((htr i _).mp h')⟩
  -- the point `γ_c` and a rational preimage
  let gq : OuterIndex Qr Q' → AdelicGroupPoints F G := fun j =>
    ((j.2.out : Qr) : AdelicGroupPoints F G)
  have hx₀ : ∀ j, ∃ x₀ : RationalGroupPoints F Q, map F Q G q (rational F Q x₀) = gq j :=
    fun j => (j.2.out).2
  -- the unfolded functions
  let Lfun : OuterIndex Qr Q' →
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) → ℝ≥0∞ :=
    fun j v => ∑' ν, ‖Φ ((wv j.1)⁻¹ * (ρ' j.1 ν : AdelicGroupPoints F G) * gq j *
      ((v : AdelicGroupPoints F G) * g))‖ₑ
  let Gfull : OuterIndex Qr Q' →
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) → ℂ :=
    fun j v => ∑' ν, Φ ((wv j.1)⁻¹ * (ρ' j.1 ν : AdelicGroupPoints F G) * gq j *
      ((v : AdelicGroupPoints F G) * g))
  let Gfun : OuterIndex Qr Q' →
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) → ℂ :=
    fun j v => if j.1 ∈ S then Gfull j v else 0
  have hterm_meas : ∀ (j : OuterIndex Qr Q') (ν : InnerCosets Pm Vr (wv j.1)),
      Measurable fun v : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (iV ≫ q)) =>
        Φ ((wv j.1)⁻¹ * (ρ' j.1 ν : AdelicGroupPoints F G) * gq j *
          ((v : AdelicGroupPoints F G) * g)) := fun j ν =>
    hΦm.comp (continuous_const.mul (continuous_subtype_val.mul continuous_const)).measurable
  have hLm : ∀ j, Measurable (Lfun j) := fun j =>
    Measurable.tsum fun ν => (hterm_meas j ν).enorm
  have hGm : ∀ j, Measurable (Gfun j) := by
    intro j
    by_cases hj : j.1 ∈ S
    · have : Gfun j = Gfull j := funext fun v => ite_eq_left hj
      rw [this]
      exact Measurable.tsum fun ν => hterm_meas j ν
    · have : Gfun j = fun _ => 0 := funext fun v => ite_eq_right hj
      rw [this]
      exact measurable_const
  have hGnorm : ∀ j v, ‖Gfun j v‖ₑ ≤ Lfun j v := by
    intro j v
    by_cases hj : j.1 ∈ S
    · change ‖if j.1 ∈ S then Gfull j v else 0‖ₑ ≤ _
      rw [ite_eq_left hj]
      exact enorm_tsum_le_tsum_enorm
    · change ‖if j.1 ∈ S then Gfull j v else 0‖ₑ ≤ _
      rw [ite_eq_right hj, enorm_zero]
      exact zero_le
  have hUC := fun j : OuterIndex Qr Q' => unfold_conj_of_measurable hN (wv j.1) (hx₀ j).choose
    (gq j) (hx₀ j).choose_spec (ρ' j.1) (hρΓ j.1) (hρ j.1) hΦm hΦP g
  -- decomposition of the series of absolute values
  have hdecL : ∀ v : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)),
      ∑' c : ParabolicRationalCosets F p,
        ‖Φ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) *
          ((v : AdelicGroupPoints F G) * g))‖ₑ = ∑' j, Lfun j v := by
    intro v
    have h := tsum_out_eq_tsum_bruhat hBD Q' hQ'm (g := fun z => ‖Φ z‖ₑ) hnPm
      ((v : AdelicGroupPoints F G) * g)
    exact h.trans (ENNReal.tsum_sigma' _)
  have hLsum_le : ∀ v, ∑' j, Lfun j v ≤ B₀ := fun v => (hdecL v).symm ▸ hS v
  -- the lower integrals
  have hLint : ∑' j, ∫⁻ v in s, Lfun j v ∂mV ≤ B₀ * mV s := by
    rw [← lintegral_tsum fun j => (hLm j).aemeasurable]
    calc ∫⁻ v in s, ∑' j, Lfun j v ∂mV ≤ ∫⁻ _ in s, B₀ ∂mV := lintegral_mono hLsum_le
      _ = B₀ * mV s := setLIntegral_const s B₀
  have hLfin : ∑' j, ∫⁻ v in s, Lfun j v ∂mV ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hB₀ hmVs) hLint
  have hLj : ∀ j, ∫⁻ v in s, Lfun j v ∂mV ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hLfin (ENNReal.le_tsum (f := fun j => ∫⁻ v in s, Lfun j v ∂mV) j)
  -- the identification
  have hBj : ∀ j : OuterIndex Qr Q', Int j.1 (gq j * g) ∧
      R j.1 (gq j * g) = ∫ v in s, Gfull j v ∂mV := by
    intro j
    obtain ⟨hlow, hint⟩ := hUC j
    have hfin : ∫⁻ x, ‖Φ ((innerAdelicPoint F G (w j.1))⁻¹ *
        ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G
          (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) * (gq j * g))‖ₑ
        ∂stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w j.1)) < ∞ := by
      rw [hlow]
      exact (hLj j).lt_top
    obtain ⟨hI, hR⟩ := hB j.1 (gq j * g) hfin
    exact ⟨hI, hR.trans (hint (hLj j))⟩
  have hnorm : ∀ j : OuterIndex Qr Q', ‖R j.1 (gq j * g)‖ₑ ≤ ∫⁻ v in s, Lfun j v ∂mV := by
    intro j
    rw [(hBj j).2]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun v => enorm_tsum_le_tsum_enorm)
  have hsumm : Summable fun j : OuterIndex Qr Q' => R j.1 (gq j * g) := by
    have h1 : ∑' j : OuterIndex Qr Q', ‖R j.1 (gq j * g)‖ₑ ≠ ∞ :=
      ne_top_of_le_ne_top hLfin (ENNReal.tsum_le_tsum hnorm)
    have h2 : Summable fun j : OuterIndex Qr Q' => ‖R j.1 (gq j * g)‖₊ := by
      apply ENNReal.tsum_coe_ne_top_iff_summable.mp
      simpa [enorm_eq_nnnorm] using h1
    exact Summable.of_norm (by simpa using NNReal.summable_coe.mpr h2)
  refine ⟨fun i c => (hBj ⟨i, c⟩).1, fun i => hsumm.sigma_factor i, ?_⟩
  -- the constant term
  have hEm : Measurable fun v : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (iV ≫ q)) => cellSeries p D Φ ((v : AdelicGroupPoints F G) * g) := by
    refine Measurable.tsum fun c => ?_
    by_cases hc : ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) ∈ D⁻¹
    · simp only [Set.indicator_of_mem hc]
      exact hΦm.comp (continuous_const.mul (continuous_subtype_val.mul continuous_const)).measurable
    · simp only [Set.indicator_of_notMem hc]
      exact measurable_const
  have hEinv : ∀ (δ : Γ) (v : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (iV ≫ q))),
      cellSeries p D Φ ((((δ : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (iV ≫ q))) * v : AdelicSubgroupPoints.adelicPoints F G
          (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) * g) =
      cellSeries p D Φ ((v : AdelicGroupPoints F G) * g) := by
    intro δ v
    have hδV : ((δ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) :
        AdelicGroupPoints F G) ∈ Vr := (mem_rationalSubgroup_range_iff _ _).mp δ.2
    have hδ : ((δ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) :
        AdelicGroupPoints F G) ∈ Gr := hVG hδV
    have h := tsum_out_indicator_mul_left (P := Pm) hΦPm hδ
      (fun z hz π hπ => mem_cells_mul_iff hex hDm hz (Qr.inv_mem (hBD.V_le hδV)) hπ)
      ((v : AdelicGroupPoints F G) * g)
    unfold cellSeries
    rw [show (((δ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) * v :
        AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) :
          AdelicGroupPoints F G) * g = ((δ : AdelicSubgroupPoints.adelicPoints F G
            (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) *
              ((v : AdelicGroupPoints F G) * g) by simp [mul_assoc]]
    exact h
  have hdec : ∀ v : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)),
      cellSeries p D Φ ((v : AdelicGroupPoints F G) * g) = ∑' j, Gfun j v := by
    intro v
    set y := (v : AdelicGroupPoints F G) * g with hy
    have h := tsum_out_eq_tsum_bruhatPoint hBD Q' hQ'm
      (g := fun z => D⁻¹.indicator (fun z => Φ (z * y)) z) (fun z hz x hx => by
        have hmem : z * x ∈ D⁻¹ ↔ x ∈ D⁻¹ := by
          rw [Set.mem_inv, Set.mem_inv, mul_inv_rev]
          have h1 := mem_cells_mul_iff hex hDm (Gr.inv_mem hx) Qr.one_mem (Pm.inv_mem hz)
          rwa [one_mul] at h1
        by_cases hxD : x ∈ D⁻¹
        · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem (hmem.mpr hxD), mul_assoc,
            hΦPm z hz]
        · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem (mt hmem.mp hxD)])
    have hterm : ∀ t : BruhatIndex Pm Qr Vr Q' wv,
        D⁻¹.indicator (fun z => Φ (z * y)) (bruhatPoint Q' t) =
          if t.1.1 ∈ S then Φ (bruhatPoint Q' t * y) else 0 := by
      intro t
      by_cases ht : t.1.1 ∈ S
      · rw [ite_eq_left ht, Set.indicator_of_mem (Set.mem_inv.mpr
          ((bruhatPoint_inv_mem_iff hBD Q' hDm t).mpr ht))]
      · rw [ite_eq_right ht, Set.indicator_of_notMem (fun hm => ht
          ((bruhatPoint_inv_mem_iff hBD Q' hDm t).mp (Set.mem_inv.mp hm)))]
    have hL := tsum_out_eq_tsum_bruhat hBD Q' hQ'm (g := fun z => ‖Φ z‖ₑ) hnPm y
    have hfin : ∑' t : BruhatIndex Pm Qr Vr Q' wv, ‖Φ (bruhatPoint Q' t * y)‖ₑ ≠ ∞ := by
      rw [← hL]
      exact ne_top_of_le_ne_top hB₀ (hS v)
    have hsum : Summable fun t : BruhatIndex Pm Qr Vr Q' wv => Φ (bruhatPoint Q' t * y) := by
      have h2 : Summable fun t : BruhatIndex Pm Qr Vr Q' wv => ‖Φ (bruhatPoint Q' t * y)‖₊ := by
        apply ENNReal.tsum_coe_ne_top_iff_summable.mp
        simpa [enorm_eq_nnnorm] using hfin
      exact Summable.of_norm (by simpa using NNReal.summable_coe.mpr h2)
    have hsum' : Summable fun t : BruhatIndex Pm Qr Vr Q' wv =>
        if t.1.1 ∈ S then Φ (bruhatPoint Q' t * y) else 0 :=
      Summable.of_norm_bounded hsum.norm fun t => by
        split_ifs
        · exact le_rfl
        · simp
    unfold cellSeries
    change ∑' c : AmbientCosets Gr Pm, D⁻¹.indicator (fun z => Φ (z * y)) ((c.out : Gr) :
      AdelicGroupPoints F G) = _
    rw [h, tsum_congr hterm, hsum'.tsum_sigma]
    refine tsum_congr fun j => ?_
    by_cases hj : j.1 ∈ S
    · change _ = if j.1 ∈ S then Gfull j v else 0
      rw [ite_eq_left hj]
      refine tsum_congr fun ν => ?_
      rw [ite_eq_left hj]
      rfl
    · change _ = if j.1 ∈ S then Gfull j v else 0
      rw [ite_eq_right hj]
      simp only [hj, ite_false, tsum_zero]
  -- assemble
  have hLHS : subgroupConstantTerm F (iV ≫ q) (cellSeries p D Φ) g =
      ∫ v in s, cellSeries p D Φ ((v : AdelicGroupPoints F G) * g) ∂mV := by
    unfold subgroupConstantTerm
    rw [normalizedRationalQuotientHaarMeasure_eq_quotientMeasure]
    exact RankinSelbergGlobal.Unfolding.integral_out_eq Γ hEm hEinv mV s
  have hGint : ∀ j : OuterIndex Qr Q', ∫ v in s, Gfun j v ∂mV =
      if j.1 ∈ S then R j.1 (gq j * g) else 0 := by
    intro j
    by_cases hj : j.1 ∈ S
    · have : Gfun j = Gfull j := funext fun v => ite_eq_left hj
      rw [this, ite_eq_left hj]
      exact (hBj j).2.symm
    · have : Gfun j = fun _ => 0 := funext fun v => ite_eq_right hj
      rw [this, ite_eq_right hj, integral_zero]
  have hsumm' : Summable fun j : OuterIndex Qr Q' =>
      if j.1 ∈ S then R j.1 (gq j * g) else 0 :=
    Summable.of_norm_bounded hsumm.norm fun j => by
      split_ifs
      · exact le_rfl
      · simp
  rw [hLHS, setIntegral_congr_fun hsm (fun v _ => hdec v)]
  rw [integral_tsum (fun j => (hGm j).aestronglyMeasurable)
    (ne_top_of_le_ne_top hLfin (ENNReal.tsum_le_tsum fun j =>
      lintegral_mono fun v => hGnorm j v))]
  rw [tsum_congr hGint, hsumm'.tsum_sigma, tsum_fintype]
  have hinner : ∀ i, ∑' c : OuterCosets Qr (Q' i),
      (if i ∈ S then R i (((c.out : Qr) : AdelicGroupPoints F G) * g) else 0) =
      if i ∈ S then ∑' c : OuterCosets Qr (Q' i), R i (((c.out : Qr) : AdelicGroupPoints F G) * g)
        else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, tsum_zero]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_ite_mem, Finset.univ_inter]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The partial series over a union of double cosets `Q(F) w_i P(F)` is left invariant under
`Q(F)`. -/
theorem cellSeries_mul_left {I : Type*}
    {w : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
    (hw : IsDoubleCosetRepresentatives F q p w) {Φ : AdelicGroupPoints F G → ℂ}
    (hΦP : ∀ z ∈ rationalImage F p, ∀ x, Φ (z * x) = Φ x)
    {D : Set (AdelicGroupPoints F G)} {S : Set I}
    (hD : ∀ i, ∀ x ∈ rationalImage F q, ∀ y ∈ rationalImage F p,
      (x * innerAdelicPoint F G (w i) * y ∈ D ↔ i ∈ S))
    {δ : AdelicGroupPoints F G} (hδ : δ ∈ rationalImage F q) (x : AdelicGroupPoints F G) :
    cellSeries p D Φ (δ * x) = cellSeries p D Φ x := by
  have hPm : rationalImage F p = (rationalSubgroup F P).map (map F P G p).toMonoidHom :=
    rationalImage_eq_map p
  have hΦPm : ∀ z ∈ (rationalSubgroup F P).map (map F P G p).toMonoidHom, ∀ x,
      Φ (z * x) = Φ x := by
    rw [← hPm]
    exact hΦP
  have hex : ∀ z ∈ rationalSubgroup F G, ∃ i, ∃ x ∈ rationalImage F q,
      ∃ y ∈ (rationalSubgroup F P).map (map F P G p).toMonoidHom,
        z = x * innerAdelicPoint F G (w i) * y := by
    rw [← hPm]
    exact fun z hz => (hw z hz).exists
  have hDm : ∀ i, ∀ x ∈ rationalImage F q,
      ∀ y ∈ (rationalSubgroup F P).map (map F P G p).toMonoidHom,
        (x * innerAdelicPoint F G (w i) * y ∈ D ↔ i ∈ S) := by
    rw [← hPm]
    exact hD
  unfold cellSeries
  exact tsum_out_indicator_mul_left (Gr := rationalSubgroup F G) hΦPm
    (rationalImage_le_rationalSubgroup q hδ)
    (fun z hz π hπ => mem_cells_mul_iff hex hDm hz ((rationalImage F q).inv_mem hδ) hπ) x

/-- A partial series of a continuous function whose terms are bounded on every compact set by a
summable sequence is continuous. -/
theorem continuous_cellSeries {Φ : AdelicGroupPoints F G → ℂ} (hΦc : Continuous Φ)
    (D : Set (AdelicGroupPoints F G))
    (hb : ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∃ β : ParabolicRationalCosets F p → ℝ, Summable β ∧
        ∀ c, ∀ g ∈ C, ‖Φ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * g)‖ ≤ β c) :
    Continuous (cellSeries p D Φ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x₀
  obtain ⟨β, hβs, hβ⟩ := hb C hC
  have hterm : ∀ c : ParabolicRationalCosets F p, Continuous fun g =>
      D⁻¹.indicator (fun z => Φ (z * g))
        ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) := by
    intro c
    by_cases hc : ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) ∈ D⁻¹
    · simp only [Set.indicator_of_mem hc]
      exact hΦc.comp (continuous_const.mul continuous_id)
    · simp only [Set.indicator_of_notMem hc]
      exact continuous_const
  have hon : ContinuousOn (fun x => ∑' c : ParabolicRationalCosets F p,
      D⁻¹.indicator (fun z => Φ (z * x)) ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G))
      C :=
    continuousOn_tsum (fun c => (hterm c).continuousOn) hβs fun c g hg =>
      (norm_indicator_le_norm_self _ _).trans (hβ c g hg)
  exact hon.continuousAt hCx

end Main

end Langlands.Global.EisensteinConstantTerm
