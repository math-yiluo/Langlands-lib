import Langlands.Covering.KazhdanPatterson.KPLeviModulusBalance
import Langlands.Covering.KazhdanPatterson.KPLeviVanishingOrbit
import Langlands.Covering.KazhdanPatterson.KPLeviVanishingRootModulus

/-! # Modulus balance for an arbitrary covered Levi orbit -/

noncomputable section

open MeasureTheory Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear Aubert.General HaarModulus
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

private theorem positiveCharacters_eq_of_diagonal {F : Type u} [Field F]
    (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) {r : ℕ} (B : BlockShape r)
    {H : Type*} [Group H] (π : H →* B.leviSubgroup F) (hπ : Function.Surjective π)
    (χ ψ : H →* ℝ≥0ˣ) (hk : ∀ x : H, π x = 1 → χ x = ψ x)
    (hd : ∀ (x : H) (t : Fin r → Fˣ), (π x).val.val = Matrix.diagonal (fun a => (t a : F)) →
      χ x = ψ x) (x : H) : χ x = ψ x := by
  let η := χ / ψ
  have hker : π.ker ≤ η.ker := fun y hy => div_eq_one.mpr (hk y hy)
  let η₀ := π.liftOfSurjective hπ ⟨η, hker⟩
  have hlift (y : H) : η₀ (π y) = η y :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨η, hker⟩ y
  let e := B.leviEquiv F
  let ξ := Jacquet.complexCharacter (η₀.comp e.toMonoidHom)
  have hξ : ∀ g : B.Levi F, ξ g = 1 := by
    apply AllField.Geometric.DiagonalCharacter.character_pi_GL hF B.size
    intro t
    obtain ⟨y, hy⟩ := hπ (e (fun a => Geometric.DiagonalCharacter.diagonalUnit (t a)))
    have hmat : (π y).val.val = Matrix.diagonal (fun a =>
        (t (B.indexEquiv.symm a).1 (B.indexEquiv.symm a).2 : F)) :=
      (congrArg (fun z : B.leviSubgroup F => z.val.val) hy).trans
        (Geometric.DiagonalCharacter.leviEmbedding_diagonalUnit B t)
    have heq : η y = 1 := div_eq_one.mpr (hd y _ hmat)
    change (Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom)
      (η₀ (e (fun a => Geometric.DiagonalCharacter.diagonalUnit (t a)))) = 1
    rw [← hy, hlift, heq, map_one]
  have hone := congrArg Units.val (hξ (e.symm (π x)))
  change ((((η₀ (e (e.symm (π x))) : ℝ≥0) : ℝ) : ℂ)) = 1 at hone
  rw [e.apply_symm_apply, hlift] at hone
  exact div_eq_one.mp (Units.ext (NNReal.coe_eq_one.mp (Complex.ofReal_eq_one.mp hone)))

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "Ṁ" I:max => kpStandardLevi σ I
local notation "P̃" I:max => kpStandardParabolic σ I
local notation "Ũ" I:max => kpStandardUnipotent σ D hn I

private theorem relativeRadical_map (I K : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ ((Ũ I).subgroupOf (Ṁ K)).map (Ṁ K).subtype ↔ x ∈ Ũ I ∧ x ∈ Ṁ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hu, hk⟩
    exact ⟨⟨x, hk⟩, hu, rfl⟩

variable {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K)

local notation "L" => (Subgroup.subgroupOf (Ṁ J) (Ṁ K))
local notation "P" => (Subgroup.subgroupOf (P̃ I) (Ṁ K))
local notation "U" => (Subgroup.subgroupOf (Ũ I) (Ṁ K))
local notation "V" => (Subgroup.subgroupOf (Ũ J) (Ṁ K))
local notation "a" => (kpLeviRepresentative σ I J K w)
local notation "X" => (V ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj a)) P :
  Subgroup (Ṁ K))

private theorem orbitRadical_map (x : σ.Extension) :
    x ∈ (X).map (Ṁ K).subtype ↔ x ∈ Ũ J ∧
      (projection σ x ∈ (kpRootShape r K).leviSubgroup F ∧
        (permutation r F w.val)⁻¹ * projection σ x * permutation r F w.val ∈
          (kpRootShape r I).parabolic F) := by
  have hmem (y : Ṁ K) : y ∈ (P).map (MulAut.conj a).toMonoidHom ↔
      (permutation r F w.val)⁻¹ * projection σ y.val * permutation r F w.val ∈
        (kpRootShape r I).parabolic F := by
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    change projection σ ((kpPermutationLift σ w.val)⁻¹ * y.val * kpPermutationLift σ w.val) ∈
      (kpRootShape r I).parabolic F ↔ _
    rw [map_mul, map_mul, map_inv, projection_kpPermutationLift]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, y.2, (hmem y).mp hy.2⟩
  · rintro ⟨hu, hk, hp⟩
    exact ⟨⟨x, hk⟩, ⟨hu, (hmem ⟨x, hk⟩).mpr hp⟩, rfl⟩

private theorem projectedOrbitRadical_pattern (g : upperUnipotent r F) :
    g.val ∈ (X).map ((projection σ).comp (Ṁ K).subtype) ↔
      ∀ ab : UpperEntryPair r, ¬orbitRadicalEntries I J K w.val ab.val →
        g.val ab.val.1 ab.val.2 = 0 :=
  (kpProjectedRadical_mem_iff σ D hn (Ṁ K).subtype (W := X) (I := J)
    (fun z => z ∈ (kpRootShape r K).leviSubgroup F ∧
      (permutation r F w.val)⁻¹ * z * permutation r F w.val ∈
        (kpRootShape r I).parabolic F)
    (orbitRadical_map σ D hn w) g.val).trans
      (and_assoc.symm.trans (mem_orbitRadical_iff_entries I J K w.val g))

include hJK in
private theorem nestedRelativeRadical_map (B : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ (((Ũ B).subgroupOf (Ṁ K)).subgroupOf L).map ((Ṁ K).subtype.comp (L).subtype) ↔
      x ∈ Ũ B ∧ x ∈ Ṁ J := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hu, hj⟩
    exact ⟨⟨⟨x, kpStandardLevi_mono σ hJK hj⟩, hj⟩, hu, rfl⟩

private theorem normalizerCharacter_eq_one_on_compactLimit
    {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    {N : Subgroup H} (hN : Jacquet.Localization.IsLimitOfCompactSubgroups N)
    {W : Subgroup G} (hW : IsClosed (W : Set G))
    (f : N →* Subgroup.normalizer (W : Set G)) (hf : Continuous f) (x : N) :
    closedNormalizerCharacter W hW (f x) = 1 :=
  positiveCharacter_eq_one_of_isLimitOfCompactSubgroups hN
    ((closedNormalizerCharacter W hW).comp f)
    ((isOpen_ker_closedNormalizerCharacter W hW).preimage hf) x

include hIK in
private theorem sourceNestedRadical_map (B : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ (((Ũ B).subgroupOf (Ṁ K)).subgroupOf ((Ṁ I).subgroupOf (Ṁ K))).map
        ((Ṁ K).subtype.comp ((Ṁ I).subgroupOf (Ṁ K)).subtype) ↔
      x ∈ Ũ B ∧ x ∈ Ṁ I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hu, hi⟩
    exact ⟨⟨⟨x, kpStandardLevi_mono σ hIK hi⟩, hi⟩, hu, rfl⟩

local notation "M" => (Subgroup.subgroupOf (Ṁ I) (Ṁ K))
local notation "Q" => (Subgroup.subgroupOf (P̃ J) (Ṁ K))
local notation "Iw" => (vanishingRoots I J w.val)
local notation "B" => (conjugateRoots (vanishingRoots I J w.val) w.val)
local notation "R" => (Subgroup.subgroupOf (Subgroup.subgroupOf (P̃ B) (Ṁ K)) L)
local notation "M'" => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ṁ B) (Ṁ K)) L)
local notation "U'" => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ũ B) (Ṁ K)) L)
local notation "M''" => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ṁ Iw) (Ṁ K)) M)
local notation "N'" => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ũ Iw) (Ṁ K)) M)

set_option maxHeartbeats 5000000 in
include hIK hJK in
/-- On an arbitrary orbit, the product of the original parabolic moduli and of the modulus of
the radical `Ũ_{I_w} ∩ M̃_I` equals the square of the radical intersection modulus times the
modulus of the target intersection parabolic. -/
theorem kpLevi_vanishingModulusBalance
    (dP : IsSemidirectDecomposition P M U)
    (dQ : IsSemidirectDecomposition Q L V)
    (dR : IsSemidirectDecomposition R M' U') :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : NonarchimedeanGroup (Ṁ K) := (kpStandardLevi_topology σ D hn K).1
    letI : LocallyCompactSpace (Ṁ K) := (kpStandardLevi_topology σ D hn K).2.1
    letI : LocallyCompactSpace L :=
      ((kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val).locallyCompactSpace
    letI : LocallyCompactSpace M :=
      ((kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val).locallyCompactSpace
    ∀ (hU : IsClosed (U : Set (Ṁ K))) (hV : IsClosed (V : Set (Ṁ K)))
      (hP : IsClosed (P : Set (Ṁ K))) (hU' : IsClosed (U' : Set L))
      (hN' : IsClosed (N' : Set M)) (hM''N' : M'' ≤ Subgroup.normalizer (N' : Set M))
      (c : M' ≃ₜ* M'') (_ : ∀ m : M', ((c m : M) : Ṁ K) = (a)⁻¹ * m.val * (a))
      (l : R),
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer l.val : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l) : M) *
          closedRestrictCharacter N' hN' M'' hM''N' (c (dR.projection l)) =
        (closedNormalizerCharacter X (hV.inter (isClosed_conjMap a hP))
          ⟨l.val.val, survivor_mem_normalizer dQ a
            (kpLeviRepresentative_vanishingParabolic_iff σ w) l.val l.2⟩ : ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l := by
  let : TopologicalSpace σ.Extension := D.topology
  have : NonarchimedeanGroup (Ṁ K) := (kpStandardLevi_topology σ D hn K).1
  have : LocallyCompactSpace (Ṁ K) := (kpStandardLevi_topology σ D hn K).2.1
  have hL : IsClosed (L : Set (Ṁ K)) :=
    (kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val
  have : LocallyCompactSpace L := hL.locallyCompactSpace
  have hM : IsClosed (M : Set (Ṁ K)) :=
    (kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val
  have : LocallyCompactSpace M := hM.locallyCompactSpace
  intro hU hV hP hU' hN' hM''N' c hc l
  let jA := (Ṁ K).subtype
  let jL := jA.comp (L).subtype
  let jM := jA.comp (M).subtype
  have hjA : IsEmbedding jA := IsEmbedding.subtypeVal
  have hjL : IsEmbedding jL := hjA.comp IsEmbedding.subtypeVal
  have hjM : IsEmbedding jM := hjA.comp IsEmbedding.subtypeVal
  have hX : IsClosed (X : Set (Ṁ K)) := hV.inter (isClosed_conjMap a hP)
  let fV : R →* Subgroup.normalizer (V : Set (Ṁ K)) :=
    (Subgroup.inclusion dQ.levi_le_normalizer).comp (R).subtype
  let fU : R →* Subgroup.normalizer (U : Set (Ṁ K)) :=
    (Subgroup.inclusion dP.levi_le_normalizer).comp
      ((M'').subtype.comp (c.toMonoidHom.comp dR.projection))
  let fN : R →* Subgroup.normalizer (N' : Set M) :=
    (Subgroup.inclusion hM''N').comp (c.toMonoidHom.comp dR.projection)
  let fX : R →* Subgroup.normalizer (X : Set (Ṁ K)) :=
    ((L).subtype.comp (R).subtype).codRestrict _
      (fun p => survivor_mem_normalizer dQ a
        (kpLeviRepresentative_vanishingParabolic_iff σ w) p.val p.2)
  let fU' : R →* Subgroup.normalizer (U' : Set L) := Subgroup.inclusion dR.le_normalizer
  let δV := (closedNormalizerCharacter V hV).comp fV
  let δU := (closedNormalizerCharacter U hU).comp fU
  let δN := (closedNormalizerCharacter N' hN').comp fN
  let δX := (closedNormalizerCharacter X hX).comp fX
  let δU' := (closedNormalizerCharacter U' hU').comp fU'
  let χ := δV * δU * δN
  let ψ := δX ^ 2 * δU'
  let ι := Subgroup.inclusion dR.levi_le
  have hLevi (m : M') : χ (ι m) = ψ (ι m) := by
    let π : M' →* (kpRootShape r B).leviSubgroup F :=
      ((projection σ).comp (jL.comp (M').subtype)).codRestrict _ (fun x => x.2)
    have hπ : Function.Surjective π := by
      intro y
      obtain ⟨z, hz⟩ := projection_surjective σ y.val
      have hzB : z ∈ Ṁ B := (mem_kpStandardLevi σ B z).mpr (hz.symm ▸ y.2)
      have hzJ := kpStandardLevi_mono σ conjugateRoots_vanishingRoots_subset hzB
      have hzK := kpStandardLevi_mono σ hJK hzJ
      exact ⟨⟨⟨⟨z, hzK⟩, hzJ⟩, hzB⟩, Subtype.ext hz⟩
    have hconj (y : M') :
        projection σ (jA (fU (ι y)).val) =
          (permutation r F w.val)⁻¹ * (π y).val * permutation r F w.val := by
      change projection σ (((c (dR.projection ⟨y, dR.levi_le y.2⟩)) : M).val.val) = _
      rw [dR.projection_levi]
      have hy := congrArg Subtype.val (hc y)
      change ((c y : M) : Ṁ K).val =
        (kpPermutationLift σ w.val)⁻¹ * y.val.val.val * kpPermutationLift σ w.val at hy
      rw [hy, map_mul, map_mul, map_inv, projection_kpPermutationLift]
      rfl
    have hconjN (y : M') :
        projection σ (jM (fN (ι y)).val) =
          (permutation r F w.val)⁻¹ * (π y).val * permutation r F w.val := hconj y
    apply positiveCharacters_eq_of_diagonal
      (AllField.Geometric.exists_ne_zero_ne_one F) (kpRootShape r B)
      π hπ (χ.comp ι) (ψ.comp ι) ?_ ?_ m
    · intro y hy
      have hy' : (π y).val = 1 := congrArg Subtype.val hy
      have hV₁ : δV (ι y) = 1 :=
        kpClosedNormalizerCharacter_eq_one σ jA (W := V) hjA.injective hV (fV (ι y)) hy'
      have hU₁ : δU (ι y) = 1 := by
        apply kpClosedNormalizerCharacter_eq_one σ jA (W := U) hjA.injective hU (fU (ι y))
        change projection σ (jA (fU (ι y)).val) = 1
        rw [hconj, hy', mul_one, inv_mul_cancel]
      have hN₁ : δN (ι y) = 1 := by
        apply kpClosedNormalizerCharacter_eq_one σ jM (W := N') hjM.injective hN' (fN (ι y))
        change projection σ (jM (fN (ι y)).val) = 1
        rw [hconjN, hy', mul_one, inv_mul_cancel]
      have hX₁ : δX (ι y) = 1 :=
        kpClosedNormalizerCharacter_eq_one σ jA (W := X) hjA.injective hX (fX (ι y)) hy'
      have hU'₁ : δU' (ι y) = 1 :=
        kpClosedNormalizerCharacter_eq_one σ jL (W := U') hjL.injective hU' (fU' (ι y)) hy'
      change δV (ι y) * δU (ι y) * δN (ι y) = δX (ι y) ^ 2 * δU' (ι y)
      rw [hV₁, hU₁, hN₁, hX₁, hU'₁, one_pow, one_mul, one_mul]
    · intro y t ht
      have htU : (projection σ (jA (fU (ι y)).val)).val =
          Matrix.diagonal (fun i => (t (w.val i) : F)) := by
        rw [hconj]
        ext i j
        rw [permutation_inv_conj_entry, ht]
        simp only [Matrix.diagonal_apply, w.val.injective.eq_iff]
      have htN : (projection σ (jM (fN (ι y)).val)).val =
          Matrix.diagonal (fun i => (t (w.val i) : F)) := htU
      have hVt := kpClosedNormalizerCharacter_relative_eq_entryProduct σ D hn jA (W := V) hjA
        (relativeRadical_map σ D hn J K) hV (fV (ι y)) t ht
      have hUt := kpClosedNormalizerCharacter_relative_eq_entryProduct σ D hn jA (W := U) hjA
        (relativeRadical_map σ D hn I K) hU (fU (ι y)) (t ∘ w.val) htU
      have hNt := kpClosedNormalizerCharacter_relative_eq_entryProduct σ D hn jM (W := N') hjM
        (sourceNestedRadical_map σ D hn hIK Iw) hN' (fN (ι y)) (t ∘ w.val) htN
      have hU't := kpClosedNormalizerCharacter_relative_eq_entryProduct σ D hn jL (W := U') hjL
        (nestedRelativeRadical_map σ D hn hJK B) hU' (fU' (ι y)) t ht
      have hXt := kpClosedNormalizerCharacter_eq_entryProduct σ D hn jA (W := X) (I := J) hjA
        (fun z : X => z.2.1) hX (fX (ι y))
        (orbitRadicalEntries I J K w.val) (fun _ hz => lt_of_kpBlock_lt _ hz.1.2)
        (projectedOrbitRadical_pattern σ D hn w) t ht
      let ν := (LocalFieldData.ofInstances F).normalizedAbsUnits
      let f (ab : Fin r × Fin r) := ν (t ab.1 / t ab.2)
      have hf (i j : Fin r) : f (j, i) = (f (i, j))⁻¹ := by
        change ν (t j / t i) = (ν (t i / t j))⁻¹
        rw [← map_inv, inv_div]
      have hb := leviRadical_entryProduct_balance_vanishing hIK hJK w f hf
      apply Units.ext
      change (δV (ι y) : ℝ≥0) * (δU (ι y) : ℝ≥0) * (δN (ι y) : ℝ≥0) =
        (δX (ι y) : ℝ≥0) ^ 2 * (δU' (ι y) : ℝ≥0)
      change (δV (ι y) : ℝ≥0) = _ at hVt
      change (δU (ι y) : ℝ≥0) = _ at hUt
      change (δN (ι y) : ℝ≥0) = _ at hNt
      change (δX (ι y) : ℝ≥0) = _ at hXt
      change (δU' (ι y) : ℝ≥0) = _ at hU't
      rw [hVt, hUt, hNt, hXt, hU't]
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, entryProduct, Units.coe_prod,
        f, ν, Function.comp_apply]
        using congrArg Units.val hb
  let ι' := Subgroup.inclusion dR.unipotent_le
  have hU'c : Jacquet.Localization.IsLimitOfCompactSubgroups U' :=
    isLimitOfCompactSubgroups_subgroupOf _ _ hL
      (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn B K)
  have huA : Continuous (fun u : U' => u.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hfV : Continuous (fV.comp ι') := huA.subtype_mk (fun u => (fV (ι' u)).2)
  have hfX : Continuous (fX.comp ι') := huA.subtype_mk (fun u => (fX (ι' u)).2)
  have hUnipotent (u : U') : χ (ι' u) = ψ (ι' u) := by
    have hV₁ : δV (ι' u) = 1 := normalizerCharacter_eq_one_on_compactLimit
      hU'c hV (fV.comp ι') hfV u
    have hU₁ : δU (ι' u) = 1 := by
      change closedRestrictCharacter U hU M dP.levi_le_normalizer
        (c (dR.projection ⟨u, dR.unipotent_le u.2⟩) : M) = 1
      rw [dR.projection_unipotent, map_one]
      exact map_one _
    have hN₁ : δN (ι' u) = 1 := by
      change closedRestrictCharacter N' hN' M'' hM''N'
        (c (dR.projection ⟨u, dR.unipotent_le u.2⟩)) = 1
      rw [dR.projection_unipotent, map_one, map_one]
    have hX₁ : δX (ι' u) = 1 := normalizerCharacter_eq_one_on_compactLimit
      hU'c hX (fX.comp ι') hfX u
    have hU'₁ : δU' (ι' u) = 1 :=
      isUnimodularModulus_of_isLimitOfCompactSubgroups U' hU' hU'c u
    change δV (ι' u) * δU (ι' u) * δN (ι' u) = δX (ι' u) ^ 2 * δU' (ι' u)
    rw [hV₁, hU₁, hN₁, hX₁, hU'₁, one_pow, one_mul, one_mul]
  have h : χ l = ψ l := by
    let m := dR.projection l
    let u : U' := ⟨m.val⁻¹ * l.val, dR.projection_inv_mul_mem l⟩
    have hl : ι m * ι' u = l := Subtype.ext (mul_inv_cancel_left _ _)
    rw [← hl, map_mul, map_mul, hLevi, hUnipotent]
  exact congrArg Units.val h

end Langlands.KazhdanPatterson
