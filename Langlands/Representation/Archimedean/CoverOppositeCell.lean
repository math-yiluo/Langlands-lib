import Langlands.Representation.Archimedean.CoverOppositeCoordinates
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The opposite cell of a lifted minimal parabolic

Opposite unipotent elements give local coordinates on the quotient by the lifted
Levi and the contracting subgroup.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura NormedSpace Topology
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem regularUnit_oppositePair : P.oppositePair.regularUnit = P.regularUnit⁻¹ :=
  Units.ext rfl

private theorem dagger_mem_contractionSpace_inv {q : 𝔸ˣ} (hq : R.dagger.units q = q)
    {x : 𝔸} (hx : x ∈ contractionSpace q) : R.dagger x ∈ contractionSpace q⁻¹ := by
  have hpow (m : ℕ) : R.dagger ((q ^ m : 𝔸ˣ) : 𝔸) = ((q ^ m : 𝔸ˣ) : 𝔸) := by
    rw [Units.val_pow_eq_pow_val, involution_apply_pow,
      show R.dagger (q : 𝔸) = q from congrArg Units.val hq]
  have hinv (m : ℕ) :
      R.dagger (((q ^ m)⁻¹ : 𝔸ˣ) : 𝔸) = (((q ^ m)⁻¹ : 𝔸ˣ) : 𝔸) := by
    have h : R.dagger.units (q ^ m) = q ^ m := Units.ext (hpow m)
    rw [← AlgebraInvolution.units_val, R.dagger.units_inv, h]
  have he (m : ℕ) : R.dagger (unitConjugation (q ^ m)⁻¹ x) =
      unitConjugation ((q⁻¹) ^ m)⁻¹ (R.dagger x) := by
    simp only [inv_pow, inv_inv, unitConjugation_apply, R.dagger.apply_mul,
      hinv, hpow, mul_assoc]
  rw [mem_contractionSpace] at hx ⊢
  simpa only [Function.comp_def, map_zero, he] using
    (R.dagger.linear.continuous_of_finiteDimensional.tendsto 0).comp hx

/-- The opposite contracting subgroup meets the product of the Levi with the
positive contracting subgroup only at the identity. -/
theorem eq_one_of_mem_oppositeContractUnits_of_mem_parabolicUnits {u : 𝔸ˣ}
    (hu : u ∈ P.oppositePair.contractUnits) (hp : u ∈ P.parabolicUnits) : u = 1 := by
  obtain ⟨z, hz, n, hn, rfl⟩ := P.mem_parabolicUnits_iff.mp hp
  let v : 𝔸 := ((z * n : 𝔸ˣ) : 𝔸) - 1
  let w : 𝔸 := ((z * n : 𝔸ˣ) : 𝔸) - z
  let B := involutionTraceForm R.dagger
  have hv : v ∈ contractionSpace P.oppositePair.regularUnit :=
    (P.oppositePair.mem_contractUnits_iff_sub_one.mp hu).2
  have hw : w ∈ contractionSpace P.regularUnit := P.mul_sub_left_mem_contractionSpace hz hn
  have hd : R.dagger w ∈ contractionSpace P.oppositePair.regularUnit := by
    rw [P.regularUnit_oppositePair]
    exact dagger_mem_contractionSpace_inv P.dagger_units_regularUnit hw
  have hc : Commute (P.oppositePair.regularUnit : 𝔸) ((z : 𝔸) - 1) :=
    (P.oppositePair.commute_regularUnit_val hz).sub_right (Commute.one_right _)
  have hvw : B v w = 0 := by
    simpa only [AlgebraInvolution.apply_apply] using
      involutionTraceForm_eq_zero_of_contraction R.dagger P.oppositePair.dagger_units_regularUnit
        hv hd
  have hvz : B v ((z : 𝔸) - 1) = 0 :=
    involutionTraceForm_eq_zero_of_commute R.dagger P.oppositePair.dagger_units_regularUnit hv hc
  have hv_eq : v = ((z : 𝔸) - 1) + w := by
    dsimp [v, w]
    abel
  have hB : B v v = 0 := by
    rw [show B v v = B v (((z : 𝔸) - 1) + w) from congrArg (B v) hv_eq,
      map_add, hvz, hvw, add_zero]
  have hv0 : v = 0 := by
    by_contra h
    exact (involutionTraceForm_self_pos R.dagger_isPositive h).ne' hB
  exact Units.ext (sub_eq_zero.mp hv0)

private theorem nilradical_le_lieAlgebra : P.nilradical ≤ R.lieAlgebra.toSubmodule :=
  iSup₂_le fun _ _ => inf_le_left

private theorem parabolicSubalgebra_le_lieAlgebra :
    P.parabolicSubalgebra ≤ R.lieAlgebra.toSubmodule :=
  sup_le inf_le_left P.nilradical_le_lieAlgebra

private theorem rootSpace_zero_comap_eq_eigenspace_zero :
    (P.rootSpace 0).comap R.lieAlgebra.toSubmodule.subtype =
      (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace 0 := by
  ext Y
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  constructor
  · intro hY
    have h := (Submodule.mem_iInf _).mp hY.2 P.regularElement
    rw [LinearMap.mem_ker] at h
    apply Subtype.ext
    change P.regular * (Y : 𝔸) - (Y : 𝔸) * P.regular = 0
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, zero_smul,
      sub_zero, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Submodule.subtype_apply,
      regularElement] using h
  · intro h
    have h' : P.regular * (Y : 𝔸) = (Y : 𝔸) * P.regular :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    refine ⟨Y.property, (Submodule.mem_iInf _).mpr fun X => ?_⟩
    rw [LinearMap.mem_ker]
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, zero_smul,
      sub_zero, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_eq_zero,
      Submodule.subtype_apply] using
      P.regular_spec Y Y.property h' X X.property

private theorem oppositeNilradical_comap_eq_biSup_eigenspace_neg :
    P.oppositePair.nilradical.comap R.lieAlgebra.toSubmodule.subtype =
      ⨆ μ ∈ {μ : ℝ | μ < 0}, (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ := by
  let f := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie
  have he (μ : ℝ) :
      (LieAlgebra.ad ℝ R.lieAlgebra P.oppositePair.regularLie).eigenspace μ =
        f.eigenspace (-μ) := by
    ext Y
    simp only [Module.End.mem_eigenspace_iff]
    change ⁅-P.regularLie, Y⁆ = μ • Y ↔ ⁅P.regularLie, Y⁆ = (-μ) • Y
    rw [neg_lie, neg_smul, neg_eq_iff_eq_neg]
  rw [P.oppositePair.nilradical_comap_eq_iwasawaNilpotentSpace,
    RealReductiveGroup.iwasawaNilpotentSpace]
  simp_rw [he]
  apply le_antisymm
  · refine iSup_le fun μ => le_iSup_of_le (-μ.val) ?_
    exact le_iSup (fun _ : -μ.val < 0 => f.eigenspace (-μ.val)) (neg_lt_zero.mpr μ.property)
  · refine iSup₂_le fun μ hμ => ?_
    exact le_iSup_of_le ⟨-μ, neg_pos.mpr hμ⟩ (by rw [neg_neg])

private theorem parabolicSubalgebra_comap_eq_biSup_eigenspace_nonneg :
    P.parabolicSubalgebra.comap R.lieAlgebra.toSubmodule.subtype =
      ⨆ μ ∈ {μ : ℝ | 0 ≤ μ}, (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ := by
  let j := R.lieAlgebra.toSubmodule.subtype
  let f := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie
  have hj :
      P.parabolicSubalgebra.comap j = (P.rootSpace 0).comap j ⊔ P.nilradical.comap j := by
    rw [← Submodule.comap_sup_map_of_injective R.lieAlgebra.toSubmodule.injective_subtype,
      parabolicSubalgebra]
    simp only [j, Submodule.map_comap_subtype, inf_eq_right.mpr
      (show P.rootSpace 0 ≤ R.lieAlgebra.toSubmodule from inf_le_left),
      inf_eq_right.mpr P.nilradical_le_lieAlgebra]
  rw [hj, P.rootSpace_zero_comap_eq_eigenspace_zero, P.nilradical_comap_eq_iwasawaNilpotentSpace,
    RealReductiveGroup.iwasawaNilpotentSpace]
  apply le_antisymm
  · apply sup_le
    · exact le_iSup_of_le 0 (le_iSup (fun _ : (0 : ℝ) ≤ 0 => f.eigenspace 0) le_rfl)
    · exact iSup_le fun μ => le_iSup_of_le μ.val
        (le_iSup (fun _ : 0 ≤ μ.val => f.eigenspace μ.val) μ.property.le)
  · refine iSup₂_le fun μ hμ => ?_
    rcases eq_or_lt_of_le (show 0 ≤ μ from hμ) with rfl | hpos
    · exact le_sup_left
    · exact (le_iSup (fun ν : {ν : ℝ // 0 < ν} => f.eigenspace ν.val) ⟨μ, hpos⟩).trans
        le_sup_right

/-- The opposite nilradical and the parabolic subalgebra split the Lie algebra. -/
theorem oppositeNilradical_sup_parabolicSubalgebra :
    P.oppositePair.nilradical ⊔ P.parabolicSubalgebra = R.lieAlgebra.toSubmodule ∧
      Disjoint P.oppositePair.nilradical P.parabolicSubalgebra := by
  let j := R.lieAlgebra.toSubmodule.subtype
  let f := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie
  let V := P.oppositePair.nilradical.comap j
  let W := P.parabolicSubalgebra.comap j
  have hv : V.map j = P.oppositePair.nilradical := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr P.oppositePair.nilradical_le_lieAlgebra]
  have hw : W.map j = P.parabolicSubalgebra := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr P.parabolicSubalgebra_le_lieAlgebra]
  have hd : Disjoint {μ : ℝ | μ < 0} {μ : ℝ | 0 ≤ μ} :=
    Set.disjoint_left.mpr fun μ h h' => (not_lt_of_ge (show 0 ≤ μ from h')) (show μ < 0 from h)
  have hdis : Disjoint V W := by
    dsimp only [V, W, j]
    rw [P.oppositeNilradical_comap_eq_biSup_eigenspace_neg,
      P.parabolicSubalgebra_comap_eq_biSup_eigenspace_nonneg]
    exact f.eigenspaces_iSupIndep.disjoint_biSup_biSup hd
  have htop : V ⊔ W = ⊤ := by
    apply top_unique
    rw [← R.iSup_eigenspace_ad_eq_top (H := P.regularLie) (R.mem_pSpace.mpr P.dagger_regular)]
    dsimp only [V, W, j]
    rw [P.oppositeNilradical_comap_eq_biSup_eigenspace_neg,
      P.parabolicSubalgebra_comap_eq_biSup_eigenspace_nonneg]
    apply iSup_le
    intro μ
    by_cases hμ : μ < 0
    · exact (le_iSup_of_le μ (le_iSup (fun _ : μ < 0 => f.eigenspace μ) hμ)).trans le_sup_left
    · exact (le_iSup_of_le μ (le_iSup (fun _ : 0 ≤ μ => f.eigenspace μ) (le_of_not_gt hμ))).trans
        le_sup_right
  rw [← hv, ← hw, ← Submodule.map_sup, htop, Submodule.map_subtype_top]
  exact ⟨rfl, Submodule.disjoint_map Subtype.val_injective hdis⟩

private theorem expUnit_mem_parabolicUnits {Y : 𝔸} (hY : Y ∈ P.parabolicSubalgebra) :
    expUnit 𝔸 Y ∈ P.parabolicUnits := by
  have hclosed := P.isClosed_parabolicUnits
  have hle : P.parabolicSubalgebra ≤ lieSubmodule P.parabolicUnits hclosed := by
    refine sup_le ?_ ?_
    · intro Z hZ
      apply (mem_lieSubmodule hclosed).mpr
      intro t
      apply P.leviUnits_le_parabolicUnits
      apply P.expUnit_mem_leviUnits (R.lieAlgebra.toSubmodule.smul_mem t hZ.1)
      intro X hX
      have h := (Submodule.mem_iInf _).mp hZ.2 ⟨X, hX⟩
      rw [LinearMap.mem_ker] at h
      have hc : Commute X Z := sub_eq_zero.mp (by
        simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, zero_smul,
          sub_zero, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h)
      exact (hc.smul_right t).symm
    · intro Z hZ
      apply (mem_lieSubmodule hclosed).mpr
      intro t
      exact P.contractUnits_le_parabolicUnits (P.expUnit_mem_contractUnits
        (P.nilradical_le_lieAlgebra (P.nilradical.smul_mem t hZ))
        (P.nilradical_le_contractionSpace (P.nilradical.smul_mem t hZ)))
  exact (isExpLieAlgebra_of_isClosed _ hclosed).expUnit_mem _ (hle hY)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

/-- The pullback of the product of the Levi with the positive contracting subgroup. -/
def coverContractingParabolic : Subgroup E :=
  P.parabolicUnits.comap (R.toUnits.comp p)

/-- Projection takes the exponential subgroup of a cover to the linear nilradical. -/
theorem project_coverN_mem_nilradicalSubgroup (hp : IsFiniteCentralCover p)
    {n : E} (hn : n ∈ P.coverN p) : p n ∈ P.nilradicalSubgroup := by
  have h : P.coverN p ≤ P.nilradicalSubgroup.comap p := by
    rw [coverN, Subgroup.closure_le]
    rintro _ ⟨Y, hY, rfl⟩
    change p (R.coverExp p Y) ∈ P.nilradicalSubgroup
    rw [R.project_coverExp p hp]
    exact P.exp_mem_nilradicalSubgroup hY
  exact h hn

theorem coverN_le_coverContractingParabolic (hp : IsFiniteCentralCover p) :
    P.coverN p ≤ P.coverContractingParabolic p :=
  fun _ hn => P.contractUnits_le_parabolicUnits
    (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup
      (P.project_coverN_mem_nilradicalSubgroup p hp hn))

theorem coverA_mem_coverContractingParabolic (hp : IsFiniteCentralCover p) (X : P.splitPart) :
    P.coverA p X ∈ P.coverContractingParabolic p :=
  P.leviUnits_le_parabolicUnits
    (P.toUnits_mem_leviUnits_iff.mpr (P.project_coverA_mem_leviSubgroup p hp X))

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coverM_le_coverContractingParabolic : P.coverM p ≤ P.coverContractingParabolic p :=
  fun _ hm => P.leviUnits_le_parabolicUnits (P.toUnits_mem_leviUnits_iff.mpr hm.1)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- In the lifted maximal compact of a minimal pair the contracting parabolic
intersects in the lifted zero Levi. -/
theorem coverMaximalCompact_inf_coverContractingParabolic (hP : IsMinimalParabolicPair P) :
    R.coverMaximalCompact p ⊓ P.coverContractingParabolic p = P.coverM p := by
  apply le_antisymm
  · intro g hg
    change p g ∈ P.zeroLeviSubgroup
    rw [P.zeroLeviSubgroup_eq_inf_of_minimal hP]
    have hgK : R.toUnits (p g) ∈ R.compactToUnits.range := by
      refine ⟨⟨p g, hg.1⟩, ?_⟩
      rw [R.compactToUnits_apply]
    exact ⟨P.toUnits_mem_leviUnits_iff.mp (P.mem_leviUnits_of_mem_compact hg.2 hgK), hg.1⟩
  · exact le_inf (P.coverM_le_coverMaximalCompact_of_minimal p hP)
      (P.coverM_le_coverContractingParabolic p)

/-- A lifted opposite unipotent in the contracting parabolic is the identity. -/
theorem eq_one_of_mem_coverOpposite_of_mem_coverContractingParabolic (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) {g : E} (hg : g ∈ P.oppositePair.coverN p)
    (h : g ∈ P.coverContractingParabolic p) : g = 1 := by
  have hb : R.toUnits (p g) = 1 :=
    P.eq_one_of_mem_oppositeContractUnits_of_mem_parabolicUnits
      (P.oppositePair.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup
        (P.oppositePair.project_coverN_mem_nilradicalSubgroup p hp hg)) h
  have hp₁ : p g = p 1 := R.toUnits_injective (by simpa only [map_one] using hb)
  exact congrArg Subtype.val
    (P.oppositePair.injective_project_coverN_of_minimal p hp
      (P.isMinimalParabolicPair_oppositePair hP) (a₁ := ⟨g, hg⟩) (a₂ := 1) hp₁)

/-- The orbit map of the opposite unipotent subgroup through the identity coset. -/
def coverOppositeCell (n : P.oppositePair.coverN p) : E ⧸ P.coverContractingParabolic p :=
  QuotientGroup.mk (n : E)

theorem injective_coverOppositeCell (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : Function.Injective (P.coverOppositeCell p) := by
  intro n₁ n₂ h
  have hmem : (n₁ : E)⁻¹ * n₂ ∈ P.coverContractingParabolic p := QuotientGroup.eq.mp h
  have h₁ := P.eq_one_of_mem_coverOpposite_of_mem_coverContractingParabolic p hp hP
    (P.oppositePair.coverN p |>.mul_mem (P.oppositePair.coverN p |>.inv_mem n₁.property)
      n₂.property) hmem
  exact Subtype.ext (inv_mul_eq_one.mp h₁)

private theorem exists_coverOppositeCell_lift_near_one (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    ∃ (O : Set E) (α : E → P.oppositePair.coverN p), IsOpen O ∧ 1 ∈ O ∧
      ContinuousOn α O ∧ ∀ g ∈ O, P.coverOppositeCell p (α g) = QuotientGroup.mk g := by
  let V := P.oppositePair.nilradical
  let W := P.parabolicSubalgebra
  have hV : V ≤ R.lieAlgebra.toSubmodule := P.oppositePair.nilradical_le_lieAlgebra
  have hW : W ≤ R.lieAlgebra.toSubmodule := P.parabolicSubalgebra_le_lieAlgebra
  obtain ⟨hsup, hd⟩ := P.oppositeNilradical_sup_parabolicSubalgebra
  obtain ⟨O, α, β, hO, h1, hα, _, hαβ, hprod⟩ :=
    R.isExpLieAlgebra.exists_exp_mul_exp hV hW hsup.ge hd
  let x (g : E) : 𝔸 := (R.toUnits (p g) : 𝔸)
  let a (g : E) : P.oppositePair.nilradicalLieSpace :=
    ⟨⟨α (x g), hV (hαβ _).1⟩, (hαβ _).1⟩
  let e := P.coverOppositeExpHomeomorph p hp hP
  have hx : Continuous x := Units.continuous_val.comp
    (R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous)
  refine ⟨x ⁻¹' O, e ∘ a, hO.preimage hx, ?_, ?_, ?_⟩
  · simpa only [Set.mem_preimage, x, map_one, Units.val_one] using h1
  · apply e.continuous.comp_continuousOn
    rw [IsEmbedding.subtypeVal.continuousOn_iff, IsEmbedding.subtypeVal.continuousOn_iff]
    exact hα.continuousOn.comp hx.continuousOn (fun _ hg => hg)
  · intro g hg
    apply QuotientGroup.eq.mpr
    have he : expUnit 𝔸 (α (x g)) * expUnit 𝔸 (β (x g)) = R.toUnits (p g) :=
      Units.ext (hprod (R.toUnits (p g)) ⟨p g, rfl⟩ hg)
    have ha : R.toUnits (p (e (a g) : E)) = expUnit 𝔸 (α (x g)) := by
      change R.toUnits (p (R.coverExp p (a g : R.lieAlgebra))) = _
      rw [R.project_coverExp p hp, R.toUnits_exp]
    change R.toUnits (p ((e (a g) : E)⁻¹ * g)) ∈ P.parabolicUnits
    rw [map_mul, map_inv, map_mul, map_inv, ha, ← he, inv_mul_cancel_left]
    exact P.expUnit_mem_parabolicUnits (hαβ _).2

/-- The opposite unipotent orbit is open and the orbit map is a homeomorphism onto it. -/
theorem isOpenEmbedding_coverOppositeCell (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : IsOpenEmbedding (P.coverOppositeCell p) := by
  have hi := P.injective_coverOppositeCell p hp hP
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (QuotientGroup.continuous_mk.comp continuous_subtype_val) hi ?_
  obtain ⟨O, α, hO, h1, hc, hα⟩ := P.exists_coverOppositeCell_lift_near_one p hp hP
  have hα1 : α 1 = 1 := hi (hα 1 h1)
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨n, hn, rfl⟩
  let T := O ∩ (fun u => n * α u) ⁻¹' S
  have hT : IsOpen T := (continuousOn_const.mul hc).isOpen_inter_preimage hO hS
  have ht : 1 ∈ T := ⟨h1, by simpa [hα1] using hn⟩
  let L := Homeomorph.mulLeft (n : E)
  have hU : IsOpen (QuotientGroup.mk '' (L '' T) : Set (E ⧸ P.coverContractingParabolic p)) :=
    QuotientGroup.isOpenMap_coe _ (L.isOpenMap _ hT)
  have hmem : P.coverOppositeCell p n ∈ QuotientGroup.mk '' (L '' T) :=
    ⟨L 1, ⟨1, ht, rfl⟩, by simp [L, coverOppositeCell]⟩
  apply Filter.mem_of_superset (hU.mem_nhds hmem)
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨n * α u, hu.2, ?_⟩
  exact QuotientGroup.mk_mul_left_cancel_iff.mpr (hα u hu.1)

/-- Opposite logarithmic coordinates embed as an open cell in the contracting quotient. -/
theorem isOpenEmbedding_coverOppositeLogCell (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    IsOpenEmbedding (P.coverOppositeCell p ∘ P.coverOppositeExpHomeomorph p hp hP) :=
  (P.isOpenEmbedding_coverOppositeCell p hp hP).comp
    (P.coverOppositeExpHomeomorph p hp hP).isOpenEmbedding

/-- The compact homogeneous space of a lifted parabolic pair. -/
abbrev CoverCompactQuotient :=
  R.coverMaximalCompact p ⧸ (P.coverM p).comap (R.coverMaximalCompact p).subtype

/-- Inclusion of the lifted compact subgroup induces a map on the homogeneous spaces. -/
def coverCompactQuotientMap : P.CoverCompactQuotient p → E ⧸ P.coverContractingParabolic p :=
  Quotient.lift (fun k : R.coverMaximalCompact p => QuotientGroup.mk (k : E)) fun k l h => by
    apply QuotientGroup.eq.mpr
    have hkl : k⁻¹ * l ∈ (P.coverM p).comap (R.coverMaximalCompact p).subtype :=
      QuotientGroup.leftRel_apply.mp h
    exact P.coverM_le_coverContractingParabolic p hkl

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coverCompactQuotientMap_mk (k : R.coverMaximalCompact p) :
    P.coverCompactQuotientMap p (QuotientGroup.mk k) = QuotientGroup.mk (k : E) :=
  rfl

theorem coverCompactQuotientMap_coverCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (g : E) :
    P.coverCompactQuotientMap p (QuotientGroup.mk (P.coverCompactCoordinate p hp hP g)) =
      QuotientGroup.mk g := by
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP g
  rw [P.coverCompactCoordinate_coverKAN p hp hP, P.coverCompactQuotientMap_mk,
    QuotientGroup.mk_mul_of_mem _ (P.coverN_le_coverContractingParabolic p hp n.property),
    QuotientGroup.mk_mul_of_mem _ (P.coverA_mem_coverContractingParabolic p hp X)]

private theorem bijective_coverCompactQuotientMap (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : Function.Bijective (P.coverCompactQuotientMap p) := by
  constructor
  · intro q₁ q₂ h
    obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [P.coverCompactQuotientMap_mk, P.coverCompactQuotientMap_mk, QuotientGroup.eq] at h
    apply QuotientGroup.eq.mpr
    have hmem : (k₁ : E)⁻¹ * k₂ ∈ R.coverMaximalCompact p ⊓ P.coverContractingParabolic p :=
      ⟨(k₁⁻¹ * k₂).property, h⟩
    rwa [P.coverMaximalCompact_inf_coverContractingParabolic p hP] at hmem
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk (P.coverCompactCoordinate p hp hP g),
      P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g⟩

private theorem isOpenMap_coverCompactQuotientMap (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : IsOpenMap (P.coverCompactQuotientMap p) := by
  intro S hS
  let T := (fun g : E => QuotientGroup.mk (P.coverCompactCoordinate p hp hP g)) ⁻¹' S
  have hT : IsOpen T :=
    hS.preimage (QuotientGroup.continuous_mk.comp (P.continuous_coverCompactCoordinate p hp hP))
  have he : P.coverCompactQuotientMap p '' S = QuotientGroup.mk '' T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨(k : E), ?_, rfl⟩
      simpa only [T, Set.mem_preimage, P.coverCompactCoordinate_compact p hp hP] using hq
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨QuotientGroup.mk (P.coverCompactCoordinate p hp hP g), hg,
        P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g⟩
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ hT

/-- The contracting quotient of a lifted minimal pair is its compact homogeneous space. -/
noncomputable def coverCompactQuotientHomeomorph (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    P.CoverCompactQuotient p ≃ₜ E ⧸ P.coverContractingParabolic p :=
  (Equiv.ofBijective _ (P.bijective_coverCompactQuotientMap p hp hP)).toHomeomorphOfContinuousOpen
    (((QuotientGroup.isQuotientMap_mk _).continuous_iff).mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val))
    (P.isOpenMap_coverCompactQuotientMap p hp hP)

/-- The compact coset of an opposite logarithmic coordinate. -/
noncomputable def coverOppositeCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (Y : P.oppositePair.nilradicalLieSpace) :
    P.CoverCompactQuotient p :=
  QuotientGroup.mk (P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra)))

theorem isOpenEmbedding_coverOppositeCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : IsOpenEmbedding (P.coverOppositeCompactCoordinate p hp hP) := by
  let e := P.coverCompactQuotientHomeomorph p hp hP
  have he : P.coverOppositeCompactCoordinate p hp hP =
      e.symm ∘ (P.coverOppositeCell p ∘ P.coverOppositeExpHomeomorph p hp hP) := by
    funext Y
    apply e.injective
    rw [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact P.coverCompactQuotientMap_coverCompactCoordinate p hp hP
      (R.coverExp p (Y : R.lieAlgebra))
  rw [he]
  exact e.symm.isOpenEmbedding.comp (P.isOpenEmbedding_coverOppositeLogCell p hp hP)

end Langlands.RealReductive.ParabolicPair
