import Langlands.BaseChange.Unitary.UnramifiedSimpleCellIntegral
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometryProof
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof

noncomputable section
open Filter MeasureTheory Topology Set
namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Function

private theorem integrate_character_values {X J L : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (v : J → L → ℂ) (H : X → J → ℂ) (hl : IsLocallyConstant H)
    (hc : IsCompact (support H)) (hv : ∀ x, ∃ (a : ℂ) (t : L), ∀ j, H x j = a * v j t) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → L), ∀ j,
      Integrable (fun x => H x j) μ ∧ (∫ x, H x j ∂μ) = ∑ i, a i * v j (t i) := by
  classical
  let S := H '' support H
  have hf : S.Finite := by
    let : TopologicalSpace (J → ℂ) := ⊥
    let := discreteTopology_bot (J → ℂ)
    exact (hc.image hl.continuous).finite_of_discrete
  let := hf.fintype
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let D := fun i => {x | H x = (e i).val}
  have hd : ∀ i, MeasurableSet (D i) := fun i => (hl.isOpen_fiber _).measurableSet
  have hk : ∀ i, IsCompact (D i) := by
    intro i
    refine hc.of_isClosed_subset (hl.isClosed_fiber _) ?_
    intro x hx
    change H x = _ at hx
    obtain ⟨y, hy, he⟩ := (e i).property
    exact show H x ≠ 0 from (hx.trans he.symm) ▸ (show H y ≠ 0 from hy)
  have he : ∀ i, ∃ (b : ℂ) (t : L), ∀ j, (e i).val j = b * v j t := by
    intro i
    obtain ⟨x, -, hx⟩ := (e i).property
    rw [← hx]
    exact hv x
  choose b t ht using he
  refine ⟨m, fun i => (μ.real (D i) : ℂ) * b i, t, fun j => ?_⟩
  let g := fun i => (D i).indicator (fun _ => (e i).val j)
  have hg : ∀ i ∈ Finset.univ, Integrable (g i) μ := by
    intro i _
    exact (integrable_indicator_iff (hd i)).mpr (integrableOn_const (hk i).measure_lt_top.ne)
  have hsum : (fun x => H x j) = fun x => ∑ i, g i x := by
    funext x
    by_cases h : H x = 0
    · rw [h, Pi.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hxi : x ∈ D i
      · rw [show g i x = (e i).val j from indicator_of_mem hxi _, ← show H x = (e i).val from hxi, h]
        rfl
      exact indicator_of_notMem hxi _
    obtain ⟨i, hi⟩ := e.surjective ⟨H x, x, h, rfl⟩
    have hxi : x ∈ D i := (congrArg Subtype.val hi).symm
    rw [Finset.sum_eq_single i, show g i x = (e i).val j from indicator_of_mem hxi _, hi]
    · intro l _ hli
      apply indicator_of_notMem
      exact fun hxl => hli (e.injective (Subtype.ext ((show H x = (e l).val from hxl).symm.trans hxi)))
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hsum]
  refine ⟨integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [integral_indicator_const _ (hd i), Complex.real_smul, ht, mul_assoc]

universe u
section Expansion
variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

private theorem eval_left (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (p : B.borel.P) (g : G) :
    B.eval χ f ((p : G) * g) =
      (B.borel.halfModulus (B.borel.projection p) : ℂ) * B.eval χ f g *
        (χ.toMonoidHom (B.borel.projection p) : ℂ) := by
  have h := B.trivialRadical.normalizedInductionFunctor_covariant_P
    χ.smoothCharacter.toSmoothRep f p g
  refine h.trans ?_
  change (1 * (B.borel.halfModulus (B.borel.projection p) : ℂ)) *
    ((χ.toMonoidHom (B.borel.projection p) : ℂ) * B.eval χ f g) = _
  ring

set_option maxHeartbeats 650000 in
/-- The simple-cell expansion from the two-cell geometry and Iwasawa decomposition. -/
theorem unramifiedSimpleCellIntegral_of_geometry {M : RationalBorelModel k B}
    {D : RationalRootModel M R} (hI : UnramifiedBorelIwasawaDecomposition M)
    (hG : UnramifiedSimpleCellGeometry R M D) : UnramifiedSimpleCellIntegral R M D := by
  classical
  intro i hi n hn U du F hF h0
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
  let J := {a : Σ χ : B.UnramifiedCharacter, B.principalSeries χ //
    ∀ κ : B.level.subgroup, B.eval a.1 a.2 κ = F κ}
  let w : G := (n.element : G)⁻¹
  let H := fun (x : U) (j : J) => B.eval j.val.1 j.val.2 (w * x)
  have fac : ∀ g : G, ∃ (p : B.borel.P) (κ : B.level.subgroup), (p : G) * κ = g := by
    intro g
    obtain ⟨p, hp, κ, hκ, he⟩ := hI g
    exact ⟨⟨p, hp⟩, ⟨κ, hκ⟩, he⟩
  have ev (x : U) (p : B.borel.P) (κ : B.level.subgroup) (e : (p : G) * κ = w * x) (j : J) :
      H x j = (B.borel.halfModulus (B.borel.projection p) : ℂ) * F κ *
        (j.val.1.toMonoidHom (B.borel.projection p) : ℂ) := by
    unfold H
    rw [← e, eval_left, j.property κ]
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨p, κ, e⟩ := fac (w * x)
    have ho : IsOpen (B.level.subgroup : Set G) := B.level.openSubgroup.isOpen
    have hc : Continuous fun y : U => (p : G)⁻¹ * (w * y) := by fun_prop
    have hn' := ho.isOpenMap_subtype_val _ (hF.isOpen_fiber (F κ))
    have hm : (p : G)⁻¹ * (w * x) ∈ Subtype.val '' {k : B.level.subgroup | F k = F κ} :=
      ⟨κ, rfl, by rw [← e, inv_mul_cancel_left]⟩
    filter_upwards [hc.continuousAt (hn'.mem_nhds hm)] with y hy
    obtain ⟨l, hl, he⟩ := hy
    have e' : (p : G) * l = w * y := by rw [he, mul_inv_cancel_left]
    funext j
    rw [ev y p l e', ev x p κ e, show F l = F κ from hl]
  have hsup : IsCompact (support H) := by
    by_cases hJ : Nonempty J
    · let j := Classical.choice hJ
      let A : Set G := Subtype.val '' {κ : B.level.subgroup | F κ ≠ 0}
      have hA : IsCompact A := by
        have : CompactSpace B.level.subgroup := isCompact_iff_compactSpace.mp B.level.isCompact
        exact ((hF.isOpen_fiber 0).isClosed_compl.isCompact).image continuous_subtype_val
      have ha : Disjoint A (B.borel.P : Set G) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨κ, hk, rfl⟩ hp
        have he := eval_left j.val.1 j.val.2 ⟨κ, hp⟩ 1
        rw [mul_one, j.property κ, show B.eval j.val.1 j.val.2 1 = 0 from (j.property 1).trans h0,
          mul_zero, zero_mul] at he
        exact hk he
      let cell := fun p : B.borel.P × U => (p.1 : G) * w * (p.2 : G)
      obtain ⟨hemb, -, hclosed⟩ := hG i hi n hn
      have hk : IsCompact (cell ⁻¹' A) := by
        apply (show IsEmbedding cell from hemb).isCompact_iff.mpr
        rw [Set.image_preimage_eq_inter_range, show A ∩ range cell =
            A ∩ ((B.borel.P : Set G) ∪ range cell) from by
          rw [inter_union_distrib_left, ha.inter_eq, empty_union]]
        exact hA.inter_right hclosed
      refine (hk.image continuous_snd).of_isClosed_subset (hl.isOpen_fiber 0).isClosed_compl ?_
      intro x hx
      obtain ⟨p, κ, he⟩ := fac (w * x)
      have hκ : F κ ≠ 0 := by
        intro h
        apply hx
        funext a
        rw [ev x p κ he a, h, mul_zero, zero_mul]
        rfl
      refine ⟨(p⁻¹, x), ⟨κ, hκ, ?_⟩, rfl⟩
      change (κ : G) = (p : G)⁻¹ * w * x
      rw [mul_assoc, ← he, inv_mul_cancel_left]
    · have h : H = 0 := by
        funext x j
        exact (hJ ⟨j⟩).elim
      rw [h, support_zero]
      exact isCompact_empty
  let v := fun (j : J) (t : B.borel.M) => (j.val.1.toMonoidHom t : ℂ)
  have hv : ∀ x, ∃ (a : ℂ) (t : B.borel.M), ∀ j, H x j = a * v j t := by
    intro x
    obtain ⟨p, κ, he⟩ := fac (w * x)
    exact ⟨_, _, ev x p κ he⟩
  have : IsFiniteMeasureOnCompacts du := by unfold du BorelData.compactOpenHaar; infer_instance
  obtain ⟨m, a, t, ht⟩ := integrate_character_values du v H hl hsup hv
  exact ⟨m, a, t, fun χ f h => ht ⟨⟨χ, f⟩, h⟩⟩

end Expansion

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

/-- The simple integral on sections vanishing at one has a finite character expansion. -/
theorem unramifiedSimpleCellIntegral (R : RootData T) [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    UnramifiedSimpleCellIntegral R M D :=
  unramifiedSimpleCellIntegral_of_geometry (unramifiedBorelIwasawaDecomposition M)
    (unramifiedSimpleCellGeometry R M D)

end Langlands.BaseChange.Unitary.PrincipalSeries
