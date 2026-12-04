import Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Group.GL.PrincipalLevelStrictContraction
import Langlands.Representation.Jacquet.IwahoriContraction
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient

/-! # Contracting central elements of covered standard Levis -/

noncomputable section

open Filter Topology

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

section Equivariance

/-- Conjugation of the standard radical of the root set `J` by an element of its Levi
subgroup. -/
def radicalConj (J : Finset (Fin (s + 1 - 1))) (d : GeneralLinear (s + 1) F)
    (hd : d ∈ (kpRootShape (s + 1) J).leviSubgroup F) :
    (kpRootShape (s + 1) J).unipotentSubgroup F →* (kpRootShape (s + 1) J).unipotentSubgroup F :=
  ((MulAut.conj d).toMonoidHom.comp
    ((kpRootShape (s + 1) J).unipotentSubgroup F).subtype).codRestrict _ fun u =>
    (Subgroup.mem_normalizer_iff.mp
      ((kpRootShape (s + 1) J).leviSubgroup_le_normalizer_unipotentSubgroup F hd) u.val).mp
      u.property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem radicalConj_apply (J : Finset (Fin (s + 1 - 1))) (d : GeneralLinear (s + 1) F)
    (hd : d ∈ (kpRootShape (s + 1) J).leviSubgroup F)
    (u : (kpRootShape (s + 1) J).unipotentSubgroup F) :
    (radicalConj J d hd u).val = d * u.val * d⁻¹ := rfl

/-- Conjugation of the opposite radical of the root set `J` by an element of its Levi
subgroup. -/
def oppositeRadicalConj (J : Finset (Fin (s + 1 - 1))) (d : GeneralLinear (s + 1) F)
    (hd : d ∈ (kpRootShape (s + 1) J).leviSubgroup F) :
    (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F →*
      (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F :=
  ((MulAut.conj d).toMonoidHom.comp
    ((kpRootShape (s + 1) J).oppositeUnipotentSubgroup F).subtype).codRestrict _ fun u =>
    (Subgroup.mem_normalizer_iff.mp
      ((kpRootShape (s + 1) J).leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F hd)
        u.val).mp u.property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem oppositeRadicalConj_apply (J : Finset (Fin (s + 1 - 1)))
    (d : GeneralLinear (s + 1) F) (hd : d ∈ (kpRootShape (s + 1) J).leviSubgroup F)
    (u : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F) :
    (oppositeRadicalConj J d hd u).val = d * u.val * d⁻¹ := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The canonical radical splitting is equivariant for conjugation by the covered Levi. -/
theorem kpBlockSplitting_conj (J : Finset (Fin (s + 1 - 1))) (z : σ.Extension)
    (hz : projection σ z ∈ (kpRootShape (s + 1) J).leviSubgroup F)
    (u : (kpRootShape (s + 1) J).unipotentSubgroup F) :
    z * kpBlockSplitting σ hn J u * z⁻¹ =
      kpBlockSplitting σ hn J (radicalConj J (projection σ z) hz u) := by
  let t : (kpRootShape (s + 1) J).unipotentSubgroup F →* σ.Extension :=
    (MulAut.conj z⁻¹).toMonoidHom.comp
      ((kpBlockSplitting σ hn J).comp (radicalConj J (projection σ z) hz))
  have ht : ∀ v, projection σ (t v) = v.val := by
    intro v
    change projection σ (z⁻¹ * kpBlockSplitting σ hn J (radicalConj J (projection σ z) hz v) *
      z⁻¹⁻¹) = v.val
    rw [map_mul, map_mul, map_inv, inv_inv, projection_kpBlockSplitting, radicalConj_apply]
    group
  have huniq := (blockUnipotentSplitting (kpRootShape (s + 1) J) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).uniq ⟨t, ht⟩
  have htu : t u = kpBlockSplitting σ hn J u :=
    congrArg (fun f : {f : (kpRootShape (s + 1) J).unipotentSubgroup F →* σ.Extension //
      ∀ a, projection σ (f a) = a.val} => f.val u) huniq
  change z⁻¹ * kpBlockSplitting σ hn J (radicalConj J (projection σ z) hz u) * z⁻¹⁻¹ =
    kpBlockSplitting σ hn J u at htu
  rw [← htu]
  group

/-- The canonical opposite radical splitting is equivariant for conjugation by the covered
Levi. -/
theorem kpOppositeBlockSplitting_conj (J : Finset (Fin (s + 1 - 1))) (z : σ.Extension)
    (hz : projection σ z ∈ (kpRootShape (s + 1) J).leviSubgroup F)
    (u : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F) :
    z * kpOppositeBlockSplitting σ hn J u * z⁻¹ =
      kpOppositeBlockSplitting σ hn J (oppositeRadicalConj J (projection σ z) hz u) := by
  let t : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F →* σ.Extension :=
    (MulAut.conj z⁻¹).toMonoidHom.comp
      ((kpOppositeBlockSplitting σ hn J).comp (oppositeRadicalConj J (projection σ z) hz))
  have ht : ∀ v, projection σ (t v) = v.val := by
    intro v
    change projection σ (z⁻¹ * kpOppositeBlockSplitting σ hn J
      (oppositeRadicalConj J (projection σ z) hz v) * z⁻¹⁻¹) = v.val
    rw [map_mul, map_mul, map_inv, inv_inv, projection_kpOppositeBlockSplitting,
      oppositeRadicalConj_apply]
    group
  have huniq := (oppositeBlockUnipotentSplitting (kpRootShape (s + 1) J) n hn
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).uniq ⟨t, ht⟩
  have htu : t u = kpOppositeBlockSplitting σ hn J u :=
    congrArg (fun f : {f : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F →* σ.Extension //
      ∀ a, projection σ (f a) = a.val} => f.val u) huniq
  change z⁻¹ * kpOppositeBlockSplitting σ hn J (oppositeRadicalConj J (projection σ z) hz u) *
    z⁻¹⁻¹ = kpOppositeBlockSplitting σ hn J u at htu
  rw [← htu]
  group

end Equivariance

section Contraction

variable {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem uniformizer_pow_mem_integer (e : ℕ) :
    ((ϖ ^ e : Fˣ) : F) ∈ (ValuativeRel.valuation F).integer := by
  rw [Units.val_pow_eq_pow_val]
  exact Subring.pow_mem _ ((Valuation.mem_integer_iff _ _).mpr hϖ.1.le) e

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ratio_eq_pow {ι : Type*} (k : ι → ℕ) {i j : ι} (hij : k j ≤ k i) :
    (ϖ ^ k i * (ϖ ^ k j)⁻¹ : Fˣ) = ϖ ^ (k i - k j) :=
  (pow_sub ϖ hij).symm

variable (J : Finset (Fin (s + 1 - 1))) (k : Fin (kpRootShape (s + 1) J).length → ℕ)
  (hk : ∀ i j : Fin (kpRootShape (s + 1) J).length, i < j → k j < k i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockScalar_mem_leviSubgroup :
    (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i) ∈
      (kpRootShape (s + 1) J).leviSubgroup F :=
  ((kpRootShape (s + 1) J).blockScalarInLevi F _).property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockScalar_pow_eq (t : ℕ) :
    (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i) ^ t =
      (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ (k i * t)) := by
  rw [← map_pow]
  congr 1
  funext i
  simp [pow_mul]

include hϖ in
/-- A covered element over a weakly dominant uniformizer block scalar conjugates the lifted
radical part of a good level into itself. -/
theorem IsKPGoodLevel.conj_mem_inf_unipotent
    (hk' : ∀ i j : Fin (kpRootShape (s + 1) J).length, i < j → k j ≤ k i)
    {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    {x : σ.Extension} (hx : x ∈ kpLevelSubgroup σ D a ⊓ kpStandardUnipotent σ D hn J) :
    g * x * g⁻¹ ∈ kpLevelSubgroup σ D a ⊓ kpStandardUnipotent σ D hn J := by
  obtain ⟨u, hu, rfl⟩ := (h.mem_inf_unipotent_iff σ D hn J x).mp hx
  have hgL : projection σ g ∈ (kpRootShape (s + 1) J).leviSubgroup F :=
    hg ▸ blockScalar_mem_leviSubgroup J k
  rw [kpBlockSplitting_conj σ hn J g hgL u]
  refine (h.mem_inf_unipotent_iff σ D hn J _).mpr ⟨_, ?_, rfl⟩
  rw [radicalConj_apply, hg]
  refine GeneralLinear.principal_upper_conj _ _ _ _ (fun i j hij => ?_) u.property hu
  rw [ratio_eq_pow k (hk' i j hij)]
  exact uniformizer_pow_mem_integer hϖ _

include hϖ in
/-- The inverse of such an element conjugates the lifted opposite radical part of a good level
into itself. -/
theorem IsKPGoodLevel.inv_conj_mem_inf_opposite
    (hk' : ∀ i j : Fin (kpRootShape (s + 1) J).length, i < j → k j ≤ k i)
    {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    {x : σ.Extension}
    (hx : x ∈ kpLevelSubgroup σ D a ⊓ (kpOppositeBlockSplitting σ hn J).range) :
    g⁻¹ * x * g ∈ kpLevelSubgroup σ D a ⊓ (kpOppositeBlockSplitting σ hn J).range := by
  obtain ⟨l, hl, rfl⟩ := (h.mem_inf_opposite_iff σ D hn J x).mp hx
  have hgL : projection σ g⁻¹ ∈ (kpRootShape (s + 1) J).leviSubgroup F := by
    rw [map_inv, hg]
    exact inv_mem (blockScalar_mem_leviSubgroup J k)
  have he := kpOppositeBlockSplitting_conj σ hn J g⁻¹ hgL l
  rw [inv_inv] at he
  rw [he]
  refine (h.mem_inf_opposite_iff σ D hn J _).mpr ⟨_, ?_, rfl⟩
  rw [oppositeRadicalConj_apply, map_inv, inv_inv, hg]
  refine GeneralLinear.principal_lower_inv_conj _ _ _ _ (fun i j hij => ?_) l.property hl
  rw [ratio_eq_pow k (hk' i j hij)]
  exact uniformizer_pow_mem_integer hϖ _

include hϖ hk in
/-- Positive powers of such an element carry every element of the lifted radical into a good
level. -/
theorem IsKPGoodLevel.exists_pow_conj_mem {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    {x : σ.Extension} (hx : x ∈ kpStandardUnipotent σ D hn J) :
    ∃ r : ℕ, g ^ r * x * (g ^ r)⁻¹ ∈ kpLevelSubgroup σ D a := by
  obtain ⟨u, rfl⟩ := (mem_kpStandardUnipotent_iff_exists_blockSplitting σ D hn J x).mp hx
  let B := kpRootShape (s + 1) J
  have hlim := B.tendsto_blockScalar_pow_conj hϖ (fun i => (k i : ℤ))
    (fun i j hij => by exact_mod_cast hk i j hij) u.property
  have hfun : (fun i => ϖ ^ (k i : ℤ)) = fun i => ϖ ^ k i := by
    funext i
    exact zpow_natCast ϖ (k i)
  rw [hfun] at hlim
  obtain ⟨r, hr⟩ := (hlim.eventually_mem
    ((Conductor.principalLevelOpenSubgroup F s a).isOpen.mem_nhds
      (Conductor.principalLevelOpenSubgroup F s a).one_mem)).exists
  refine ⟨r, ?_⟩
  have hgL : projection σ (g ^ r) ∈ B.leviSubgroup F := by
    rw [map_pow, hg]
    exact pow_mem (blockScalar_mem_leviSubgroup J k) r
  rw [kpBlockSplitting_conj σ hn J (g ^ r) hgL u]
  refine ((h.mem_inf_unipotent_iff σ D hn J _).mpr ⟨_, ?_, rfl⟩).1
  rw [radicalConj_apply, map_pow, hg]
  exact hr

include hϖ hk in
/-- Inverse powers of such an element contract the lifted opposite radical part of a good level
uniformly into every open subgroup. -/
theorem IsKPGoodLevel.exists_pow_inv_conj_mem {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    (L : @OpenSubgroup σ.Extension _ D.topology) :
    ∃ t : ℕ, ∀ x ∈ kpLevelSubgroup σ D a ⊓ (kpOppositeBlockSplitting σ hn J).range,
      (g ^ t)⁻¹ * x * g ^ t ∈ L := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨a', ha', hsub⟩ := exists_isKPGoodLevel_subset σ D hn L.mem_nhds_one
  refine ⟨a', fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := (h.mem_inf_opposite_iff σ D hn J x).mp hx
  let B := kpRootShape (s + 1) J
  have hgt : projection σ (g ^ a') = B.blockScalar F (fun i => ϖ ^ (k i * a')) := by
    rw [map_pow, hg, blockScalar_pow_eq]
  have hgL : projection σ (g ^ a')⁻¹ ∈ B.leviSubgroup F := by
    rw [map_inv, hgt]
    exact inv_mem ((B.blockScalarInLevi F _).property)
  have he := kpOppositeBlockSplitting_conj σ hn J (g ^ a')⁻¹ hgL l
  rw [inv_inv] at he
  rw [he]
  have hmem : (oppositeRadicalConj J (projection σ (g ^ a')⁻¹) hgL l).val ∈
      Conductor.principalLevelSubgroup F s a' := by
    rw [oppositeRadicalConj_apply, map_inv, inv_inv, hgt]
    refine Conductor.principalLevelSubgroup_antitone F s (show a' ≤ a' + a by omega) ?_
    refine B.blockScalar_inv_conj_mem_principalLevel _ a' a (fun i j hij => ?_) l.property hl
    have hkij := hk i j hij
    obtain ⟨c, hc, hce⟩ := GeneralLinear.exists_uniformizer_pow_mem_maximalIdeal_pow hϖ
      (k i * a' - k j * a')
    refine ⟨c, Ideal.pow_le_pow_right ?_ hc, ?_⟩
    · have : k j * a' + a' ≤ k i * a' := by nlinarith
      omega
    · rw [hce, ratio_eq_pow (fun i => k i * a') (Nat.mul_le_mul_right a' hkij.le)]
  apply hsub
  rw [← ha'.lower J _ hmem]
  exact ⟨⟨_, ha'.le_base hmem⟩, hmem, rfl⟩

end Contraction

section Central

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A lift of a block scalar matrix lies in the covered Levi, and its `n`-th power is central
there. -/
theorem mem_kpStandardLevi_and_pow_mem_center (J : Finset (Fin (s + 1 - 1)))
    (c : Fin (kpRootShape (s + 1) J).length → Fˣ) {w : σ.Extension}
    (hw : projection σ w = (kpRootShape (s + 1) J).blockScalar F c) :
    ∃ hmem : w ∈ kpStandardLevi σ J,
      (⟨w, hmem⟩ : kpStandardLevi σ J) ^ n ∈ Subgroup.center (kpStandardLevi σ J) := by
  have hmem : w ∈ kpStandardLevi σ J := by
    rw [mem_kpStandardLevi, hw]
    exact ((kpRootShape (s + 1) J).blockScalarInLevi F c).property
  refine ⟨hmem, pow_mem_center_of_coveredLeviBlockProjection_mem_center σ
    (kpRootShape (s + 1) J) ⟨w, hmem⟩ ?_⟩
  have hproj : coveredLeviBlockProjection (kpRootShape (s + 1) J) σ ⟨w, hmem⟩ =
      (kpRootShape (s + 1) J).blockScalarLevi F c := by
    apply (kpRootShape (s + 1) J).leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    exact hw
  rw [hproj, Subgroup.mem_center_iff]
  intro m
  exact ((kpRootShape (s + 1) J).blockScalarLevi_commute F c m).symm

end Central

section Assembly

variable {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (J : Finset (Fin (s + 1 - 1))) (k : Fin (kpRootShape (s + 1) J).length → ℕ)
  (hk : ∀ i j : Fin (kpRootShape (s + 1) J).length, i < j → k j < k i)

include hϖ hk in
/-- An element of the covered Levi that commutes with it and lies over a block scalar matrix
whose uniformizer exponents strictly decrease along the blocks is an Iwahori contraction of every
good lifted level. -/
theorem IsKPGoodLevel.isIwahoriContraction {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    (hgM : g ∈ kpStandardLevi σ J) (hcen : ∀ m ∈ kpStandardLevi σ J, g * m = m * g) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.IsIwahoriContraction (kpLevelOpenSubgroup σ D a)
      (kpStandardUnipotent σ D hn J) (kpStandardLevi σ J)
      (kpOppositeBlockSplitting σ hn J).range g := by
  let _ : TopologicalSpace σ.Extension := D.topology
  exact
    { mem_levi := hgM
      factor := h.factor σ D hn J
      upper := fun _ hu => h.conj_mem_inf_unipotent σ D hn hϖ J k
        (fun i j hij => (hk i j hij).le) hg hu
      levi := fun m hm => by
        have hgm : g⁻¹ * m * g = m := by
          rw [mul_assoc, ← hcen m hm.2, inv_mul_cancel_left]
        rw [hgm]
        exact hm
      lower := fun _ hl => h.inv_conj_mem_inf_opposite σ D hn hϖ J k
        (fun i j hij => (hk i j hij).le) hg hl
      exhaust := fun _ hx => h.exists_pow_conj_mem σ D hn hϖ J k hk hg hx
      contract := fun L => h.exists_pow_inv_conj_mem σ D hn hϖ J k hk hg L }

include hϖ hk in
/-- Such an element has Iwahori contraction data on good lifted levels with arbitrarily small
intersections with the covered Levi. -/
theorem hasIwahoriContractionBasisAt_kpStandard {g : σ.Extension}
    (hg : projection σ g = (kpRootShape (s + 1) J).blockScalar F (fun i => ϖ ^ k i))
    (hgM : g ∈ kpStandardLevi σ J) (hcen : ∀ m ∈ kpStandardLevi σ J, g * m = m * g) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Jacquet.HasIwahoriContractionBasisAt
      (kpStandardUnipotent σ D hn J) (kpStandardLevi σ J)
      (kpOppositeBlockSplitting σ hn J).range g := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro L
  obtain ⟨V, hV, hVL⟩ := isOpen_induced_iff.mp L.isOpen
  have hV1 : (1 : σ.Extension) ∈ V := by
    have h1 : (1 : kpStandardLevi σ J) ∈ (L : Set (kpStandardLevi σ J)) := L.one_mem
    rw [← hVL] at h1
    exact h1
  obtain ⟨a, ha, hsub⟩ := exists_isKPGoodLevel_subset σ D hn (hV.mem_nhds hV1)
  refine ⟨kpLevelOpenSubgroup σ D a, isCompact_kpLevelSubgroup σ D a, ?_,
    ha.isIwahoriContraction σ D hn hϖ J k hk hg hgM hcen⟩
  intro x hx
  have hxV : (x : σ.Extension) ∈ V := hsub hx
  change x ∈ (L : Set (kpStandardLevi σ J))
  rw [← hVL]
  exact hxV

end Assembly

end Langlands.KazhdanPatterson
