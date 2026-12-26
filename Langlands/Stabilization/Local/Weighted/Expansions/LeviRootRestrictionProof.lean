import Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Langlands.Stabilization.Local.Weighted.Expansions.LiftWeightProof

/-! # Root restriction and reindexing for induction -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v
namespace LeviRootRestriction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype K] (D : LeviRootRestriction E I K)
  {L : Submodule ℝ E} {B : Finset (K → ℤ)}

private def castRoot {J : Type} : (J → ℤ) →ₗ[ℤ] (J → ℝ) where
  toFun m i := (m i : ℝ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma cast_pull (β : K → ℤ) :
    pullReal D.M (castRoot β) = castRoot (integralPull D.M β) := by
  ext i
  simp [pullReal, castRoot, integralPull, pullChar]

private lemma components (hL : L ∈ D.levis) : D.aG ≤ L ∧ L ≤ D.aR ∧
    Function.Bijective (descentProjection D.aM D.aG D.aR L) := by
  obtain ⟨hl, hd⟩ := Finset.mem_filter.mp hL
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hl
  have h : D.aG ≤ liftLevi D.aR D.b B := by
    refine le_inf (Submodule.le_orthogonal_iff_le_orthogonal.mpr (Submodule.span_le.mpr ?_))
      (D.hGM.trans D.hMR)
    rintro _ ⟨β, rfl⟩
    exact (D.realizes β (Finset.mem_powerset.mp hB β.property)).1.2
  exact ⟨h, inf_le_right, (dDescent_ne_zero_iff D.hGM D.hMR h).mp hd⟩

private lemma inj_real (hL : L ∈ D.levis) : Set.InjOn (pullReal D.M)
    ((D.aR ⊓ Lᗮ : Submodule ℝ E).comap D.f) := by
  intro x hx y hy he
  have hz : pullReal D.M (x - y) = 0 := by rw [map_sub, he, sub_self]
  have hm : D.f (x - y) ∈ D.aR ⊓ Lᗮ := by rw [map_sub]; exact Submodule.sub_mem _ hx hy
  have hv : (⟨D.f (x - y), hm⟩ : (D.aR ⊓ Lᗮ : Submodule ℝ E)) = 0 := by
    apply (D.components hL).2.2.1
    rw [map_zero]
    exact Subtype.ext (D.kernel _ hz)
  apply D.inj
  rw [← sub_eq_zero, ← map_sub]
  exact congrArg Subtype.val hv

private lemma mem_real (hβ : ∀ β ∈ B, β ∈ D.lower L) (β) (hb : β ∈ B) :
    castRoot β ∈ (D.aR ⊓ Lᗮ : Submodule ℝ E).comap D.f := by
  obtain ⟨hs, hm⟩ := Finset.mem_filter.mp (hβ β hb)
  obtain ⟨ha, t, _, ht⟩ := D.realizes _ hs
  change D.f (fun k => (β k : ℝ)) ∈ (D.aR ⊓ Lᗮ : Submodule ℝ E)
  rw [ht]
  exact Submodule.smul_mem _ t ⟨ha.1, hm⟩

lemma inj_lattice (hL : L ∈ D.levis) :
    Set.InjOn (integralPull D.M) (rootLattice (D.lower L)) := by
  let V := (D.aR ⊓ Lᗮ : Submodule ℝ E).comap D.f
  have h : rootLattice (D.lower L) ≤ (V.restrictScalars ℤ).comap castRoot :=
    Submodule.span_le.mpr (fun β hβ => D.mem_real (B := D.lower L) (L := L) (fun _ h => h) β hβ)
  intro x hx y hy he
  have hz := D.inj_real hL (x₁ := castRoot x) (x₂ := castRoot y) (h hx) (h hy)
    (by rw [D.cast_pull, D.cast_pull, he])
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun hz i)

lemma root_mem (hL : L ∈ D.levis) (β) (hβ : β ∈ D.lower L) : integralPull D.M β ∈ D.T := by
  have hs := (Finset.mem_filter.mp hβ).1
  refine D.restricts _ hs fun he => D.nonzero ?_
  have e := D.inj_lattice hL (Submodule.subset_span hβ) (Submodule.zero_mem _)
    (he.trans (map_zero _).symm)
  exact e ▸ hs

lemma inj_lower (hL : L ∈ D.levis) : Set.InjOn (integralPull D.M) (D.lower L) :=
  (D.inj_lattice hL).mono Submodule.subset_span

lemma permitted (hL : L ∈ D.levis) {n : ℕ} {β : Fin n → K → ℤ} (h : Permitted (D.lower L) β) :
    Permitted D.T (integralPull D.M ∘ β) := by
  refine ⟨fun i => D.root_mem hL _ (h.1 i), ?_⟩
  have hl : LinearIndependent ℝ (castRoot ∘ β) := h.2
  have hi := hl.map_injOn (pullReal D.M) ((D.inj_real hL).mono (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact D.mem_real (B := D.lower L) (fun _ h => h) _ (h.1 i))))
  simp only [Function.comp_def, D.cast_pull] at hi
  exact hi

lemma class_mem (hL : L ∈ D.levis) (J') (h : J' ∈ classes (D.lower L) D.n) :
    J'.map (integralPull D.M) ∈ classes D.T D.n := by
  obtain ⟨β, hβ, rfl⟩ := mem_classes.mp h
  refine mem_classes.mpr ⟨_, D.permitted hL hβ, ?_⟩
  rw [lattice, lattice, Submodule.map_span, Set.range_comp]

lemma above_card (hL : L ∈ D.levis) (J : Submodule ℤ (I → ℤ)) : (D.above L J).card ≤ 1 := by
  have hle : ∀ H ∈ D.above L J, H ≤ rootLattice (D.lower L) := fun _ h =>
    le_of_mem_classes (Finset.mem_filter.mp h).1 fun _ hβ => Submodule.subset_span hβ
  have hsub : ∀ H ∈ D.above L J, ∀ K' ∈ D.above L J, H ≤ K' := by
    intro H hH K' hK β hβ
    have hm : integralPull D.M β ∈ K'.map (integralPull D.M) := by
      rw [(Finset.mem_filter.mp hK).2, ← (Finset.mem_filter.mp hH).2]
      exact Submodule.mem_map.mpr ⟨_, hβ, rfl⟩
    obtain ⟨γ, hγ, he⟩ := Submodule.mem_map.mp hm
    exact (D.inj_lattice hL (hle _ hK hγ) (hle _ hH hβ) he) ▸ hγ
  exact Finset.card_le_one.mpr fun H hH K' hK => le_antisymm (hsub H hH K' hK) (hsub K' hK H hH)

lemma basis_image (hL : L ∈ D.levis) (hB : B ∈ rootBases (D.lower L) D.n) :
    liftLevi D.aR D.b B = L ∧ B.image (integralPull D.M) ∈ rootBases D.T D.n := by
  obtain ⟨β, hβ, he⟩ := mem_rootBases.mp hB
  refine ⟨?_, mem_rootBases.mpr ⟨_, D.permitted hL hβ, ?_⟩⟩
  · let W := Submodule.span ℝ (Set.range fun γ : B => D.b γ)
    let V := (D.aR ⊓ Lᗮ : Submodule ℝ E)
    have hw : W ≤ V := Submodule.span_le.mpr <| by
      rintro _ ⟨γ, rfl⟩
      obtain ⟨i, hi⟩ := (show γ.val ∈ Set.range β by rw [he]; exact γ.property)
      obtain ⟨hs, hm⟩ := Finset.mem_filter.mp (hβ.1 i)
      change D.b γ.val ∈ V
      rw [← hi]
      exact ⟨(D.realizes _ hs).1.1, hm⟩
    have hf : LinearIndependent ℝ (castRoot ∘ β) := hβ.2
    have hi := hf.map' D.f (LinearMap.ker_eq_bot.mpr D.inj)
    have hspan : Submodule.span ℝ (Set.range (D.f ∘ castRoot ∘ β)) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨_, t, _, ht⟩ := D.realizes _ (Finset.mem_filter.mp (hβ.1 i)).1
      change D.f (fun k => (β i k : ℝ)) ∈ W
      rw [ht]
      have hb : β i ∈ (B : Set (K → ℤ)) := he ▸ Set.mem_range_self i
      exact W.smul_mem t (Submodule.subset_span ⟨⟨β i, hb⟩, rfl⟩)
    have hdim : Module.finrank ℝ V = D.n :=
      (LinearEquiv.ofBijective _ (D.components hL).2.2).finrank_eq
    have hWV : W = V := Submodule.eq_of_le_of_finrank_le hw <| by
      rw [hdim]
      have hfin := Submodule.finrank_mono hspan
      rwa [finrank_span_eq_card hi, Fintype.card_fin] at hfin
    change Wᗮ ⊓ D.aR = L
    rw [hWV, show V = Lᗮ ⊓ D.aR from inf_comm _ _,
      Submodule.orthogonal_inf_orthogonal_inf_of_le (D.components hL).2.1]
  · rw [Set.range_comp, he, Finset.coe_image]

lemma basis_lift {A : Finset (I → ℤ)} (hA : A ∈ rootBases D.T D.n)
    (hB : B ∈ rootLifts D.S (integralPull D.M) A) :
    B ∈ rootBases (D.lower (liftLevi D.aR D.b B)) D.n := by
  obtain ⟨hs, hj, he⟩ := mem_rootLifts.mp hB
  obtain ⟨α, hα, ha⟩ := mem_rootBases.mp hA
  have h : ∀ i, ∃ γ ∈ B, integralPull D.M γ = α i := by
    intro i
    apply Finset.mem_image.mp
    rw [he, ← Finset.mem_coe, ← ha]
    exact Set.mem_range_self i
  choose β hb e using h
  refine mem_rootBases.mpr ⟨β, ⟨fun i => Finset.mem_filter.mpr ⟨hs (hb i), ?_⟩, ?_⟩, ?_⟩
  · let W := Submodule.span ℝ (Set.range fun γ : B => D.b γ)
    have hWL : W ≤ (liftLevi D.aR D.b B)ᗮ :=
      Submodule.le_orthogonal_iff_le_orthogonal.mpr inf_le_left
    exact hWL <| Submodule.subset_span ⟨⟨β i, hb i⟩, rfl⟩
  · change LinearIndependent ℝ (castRoot ∘ β)
    apply LinearIndependent.of_comp (pullReal D.M)
    simp only [Function.comp_def, D.cast_pull, e]
    exact hα.2
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr hb) ?_
    intro γ hγ
    have hm : integralPull D.M γ ∈ Set.range α := by
      rw [ha, ← he]
      exact Finset.mem_image_of_mem _ hγ
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, hj (hb i) hγ ((e i).trans hi)⟩

lemma lattice_image (B : Finset (K → ℤ)) :
    rootLattice (B.image (integralPull D.M)) = (rootLattice B).map (integralPull D.M) := by
  rw [rootLattice, rootLattice, Submodule.map_span, Finset.coe_image]

lemma sum_lifts (J : Submodule ℤ (I → ℤ))
    (hd : ∀ A ∈ basesIn D.T D.n J, ∀ B ∈ rootLifts D.S (integralPull D.M) A,
      descentD D.aG D.aR D.aM (liftLevi D.aR D.b B) ≠ 0)
    {Y : Type v} [AddCommMonoid Y] (w : Finset (K → ℤ) → Y) :
    (∑ A ∈ basesIn D.T D.n J, ∑ B ∈ rootLifts D.S (integralPull D.M) A, w B) =
      ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, ∑ B ∈ basesIn (D.lower L) D.n J', w B := by
  conv_rhs =>
    enter [2, L]
    rw [Finset.sum_sigma']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨liftLevi D.aR D.b x.2, rootLattice x.2, x.2⟩)
    (fun y _ => ⟨y.2.2.image (integralPull D.M), y.2.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨A, B⟩ hx
    obtain ⟨hA, hB⟩ := Finset.mem_sigma.mp hx
    have hb := D.basis_lift (mem_basesIn.mp hA).1 hB
    obtain ⟨hs, _, he⟩ := mem_rootLifts.mp hB
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨B, Finset.mem_powerset.mpr hs, rfl⟩, hd A hA B hB⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨rootLattice_mem hb, ?_⟩, mem_basesIn.mpr ⟨hb, rfl⟩⟩⟩
    exact (D.lattice_image B).symm.trans ((congrArg rootLattice he).trans (mem_basesIn.mp hA).2)
  · rintro ⟨L, J', B⟩ hy
    simp only [Finset.mem_sigma] at hy
    obtain ⟨hL, hJ, hB⟩ := hy
    obtain ⟨hb, he⟩ := mem_basesIn.mp hB
    have hs : B ⊆ D.lower L := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    refine Finset.mem_sigma.mpr ⟨mem_basesIn.mpr ⟨(D.basis_image hL hb).2, ?_⟩,
      mem_rootLifts.mpr ⟨hs.trans (Finset.filter_subset _ _), (D.inj_lower hL).mono hs, rfl⟩⟩
    exact (D.lattice_image B).trans ((congrArg (Submodule.map (integralPull D.M)) he).trans
      (Finset.mem_filter.mp hJ).2)
  · rintro ⟨A, B⟩ hx
    have he := (mem_rootLifts.mp (Finset.mem_sigma.mp hx).2).2.2
    exact congrArg (fun A => Sigma.mk A B) he
  · rintro ⟨L, J', B⟩ hy
    simp only [Finset.mem_sigma] at hy
    obtain ⟨hL, _, hB⟩ := hy
    obtain ⟨hb, he⟩ := mem_basesIn.mp hB
    have hl := (D.basis_image hL hb).1
    exact congrArg₂ (fun L J' => Sigma.mk L (Sigma.mk J' B)) hl he

end LeviRootRestriction

theorem leviRootRestriction : LeviRootRestrictionStatement.{u,v} := by
  intro E _ _ _ I K _ D
  exact ⟨fun L hL => ⟨D.root_mem hL, D.inj_lower hL, D.class_mem hL, D.above_card hL,
      fun _ => D.basis_image hL⟩,
    fun J hd _ _ w => D.sum_lifts J hd w⟩

end Langlands.Stabilization.Local.Weighted.Expansions
