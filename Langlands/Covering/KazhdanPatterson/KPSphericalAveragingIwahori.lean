import Langlands.Covering.KazhdanPatterson.KPIwahoriWeylCoordinates
import Langlands.Covering.KazhdanPatterson.KPExceptionalSphericalAveragingStatement
import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Hecke.ActionIntegrand
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The lifted Iwahori in spherical averaging -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape lowerTriangularSubgroup upperTriangularSubgroup upperUnipotent
  lowerUnipotent mem_lowerTriangularSubgroup_iff weylLong)
open GeneralLinear.BlockShape (singletons singletons_index)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open BushnellKutzko.SplitTypeJacquet (J0 blkOf)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

local notation "q" => projection σ
local notation "I₀" => J0 F (blkOf (singletons (m + 1)))
local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)
local notation "K" => D.lift.range
local notation "N₀" => kpBorelRadical D hn ⊓ K
local notation "L₀" => K ⊓ (lowerTriangularSubgroup (m + 1) F).comap q
local notation "B" => singletons (m + 1)
local notation "G" => GeneralLinear (m + 1) F
local notation "O" => FML.ringOfIntegers F
local notation "M" => leviPreimage B σ

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem projection_mem_base {x : σ.Extension} (hx : x ∈ K) : q x ∈ D.base := by
  obtain ⟨k, rfl⟩ := hx
  rw [D.projects]
  exact k.property

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem projection_injOn_lift_range : Set.InjOn q K := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
  rw [D.projects, D.projects] at h
  exact congrArg D.lift (Subtype.ext h)

/-- The intersection of the upper radical with the lifted integral level lies in the Iwahori. -/
theorem integralBorelRadical_le_liftedUpperIwahori
    (hD : IsKPNormalizedIntegralSplitData σ D hn) : N₀ ≤ I := by
  intro x hx
  refine ⟨hx.2, mem_iwahori_of_mem_integralSubgroup_of_mem_upperTriangular ?_ ?_⟩
  · have h := projection_mem_base (D := D) hx.2
    change q x ∈ D.base.toSubgroup at h
    rwa [hD.1] at h
  · exact (kpParabolicRadical_projection_mem_upperUnipotent σ D hn B hx.1).1

/-- In the lifted upper Iwahori, the integral lower triangular and upper unipotent
factors are lifted by the integral splitting. -/
theorem exists_liftedLowerTriangular_mul_borelRadical_of_mem_liftedUpperIwahori
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {g : σ.Extension} (hg : g ∈ I) :
    ∃ l ∈ L₀, ∃ u ∈ N₀, g = l * u := by
  change g ∈ K ∧ q g ∈ I₀ at hg
  obtain ⟨l, u, hl, hu, he⟩ :=
    exists_integral_lowerTriangular_mul_upperUnipotent_of_mem_iwahori (q g) hg.2
  have hbase {x : G} (hx : x ∈ BushnellKutzko.SplitTypeJacquet.Kint F m) : x ∈ D.base := by
    change x ∈ D.base.toSubgroup
    rw [hD.1]
    exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ((Conductor.mem_integralSubgroup _ _ _).mp hx)
  let l₀ : D.base := ⟨l.val, hbase hl⟩
  let u₀ : D.base := ⟨u.val, hbase hu⟩
  refine ⟨D.lift l₀, ⟨⟨l₀, rfl⟩, ?_⟩, D.lift u₀, ⟨hD.2.2.2 u₀ u.property, ⟨u₀, rfl⟩⟩, ?_⟩
  · change q (D.lift l₀) ∈ lowerTriangularSubgroup (m + 1) F
    rw [D.projects]
    exact l.property
  · obtain ⟨k, hk⟩ := hg.1
    rw [← hk, D.projects] at he
    rw [← hk, ← map_mul]
    exact congrArg D.lift (Subtype.ext he)

private theorem kpOppositeRadicalSection_mem_lift_range
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (u : (B).oppositeUnipotentSubgroup F)
    (hu : u.val ∈ D.base) : kpOppositeRadicalSection σ hn B u ∈ K := by
  let w := sectionMap σ (weylLong (m + 1) F)
  have hw : w ∈ K := permutationSection_mem_range hD Fin.revPerm
  have hwq : q w = weylLong (m + 1) F := projection_sectionMap σ _
  have hu' : u.val ∈ lowerUnipotent (m + 1) F :=
    singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent F (m + 1) ▸ u.property
  let v : upperUnipotent (m + 1) F := ⟨q w * u.val * (q w)⁻¹, by
    rw [hwq]
    exact hu'⟩
  let v₀ : D.base :=
    ⟨v.val, mul_mem (mul_mem (projection_mem_base hw) hu) (inv_mem (projection_mem_base hw))⟩
  have hv : kpUpperUnipotentLift σ hn v = D.lift v₀ := by
    have hvq : q (D.lift v₀) = v.val := D.projects _
    have h := kpUpperUnipotentLift_projection σ D hn (hD.2.2.2 v₀ v.property)
      (hvq.symm ▸ v.property)
    exact (congrArg (kpUpperUnipotentLift σ hn) (Subtype.ext hvq)).symm.trans h
  have hv' : (q w)⁻¹ * v.val * q w = u.val := by
    change (q w)⁻¹ * (q w * u.val * (q w)⁻¹) * q w = u.val
    group
  obtain ⟨u', hLift⟩ := inv_mul_kpUpperUnipotentLift_mul_mem σ hn w v (hv'.symm ▸ hu')
  change kpOppositeRadicalSection σ hn B u' = _ at hLift
  have hp := congrArg q hLift
  rw [projection_kpOppositeRadicalSection, map_mul, map_mul, map_inv,
    projection_kpUpperUnipotentLift, hv'] at hp
  have he : u' = u := Subtype.ext hp
  rw [he, hv] at hLift
  rw [hLift]
  exact mul_mem (mul_mem (inv_mem hw) ⟨v₀, rfl⟩) hw

private theorem exists_oppositeRadical_mul_torus_of_mem_liftedLower
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {l : σ.Extension} (hl : l ∈ L₀) :
    ∃ (u : (B).oppositeUnipotentSubgroup F) (t : M), u.val ∈ D.base ∧ t.val ∈ K ∧
      l = kpOppositeRadicalSection σ hn B u * t.val := by
  have hbase := projection_mem_base hl.1
  have htri := (mem_lowerTriangularSubgroup_iff (q l)).mp hl.2
  have hidx (i : Fin (m + 1)) : (B).index i 0 = i := singletons_index i 0
  let x : (B).oppositeParabolic F := ⟨q l, by
    apply ((B).mem_oppositeParabolic_iff F _).mpr
    intro i j a b hij
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [hidx i, hidx j]
    exact htri i j hij⟩
  let d := (B).leviEmbedding F ((B).oppositeLeviProjection F x)
  have hentry (y : (B).oppositeParabolic F) (hy : ∀ i j, y.val i j ∈ O) (i j : Fin (m + 1)) :
      (B).leviEmbedding F ((B).oppositeLeviProjection F y) i j ∈ O := by
    by_cases hij : i = j
    · subst j
      have h := (B).leviEmbedding_apply_same F ((B).oppositeLeviProjection F y) i 0 0
      rw [BlockShape.oppositeLeviProjection_apply, hidx i] at h
      rw [h]
      exact hy i i
    · have h := (B).leviEmbedding_apply_ne F ((B).oppositeLeviProjection F y) 0 0 hij
      rw [hidx i, hidx j] at h
      rw [h]
      exact zero_mem O
  have hd : d ∈ D.base := by
    change d ∈ D.base.toSubgroup
    change q l ∈ D.base.toSubgroup at hbase
    rw [hD.1] at hbase ⊢
    obtain ⟨ha, hb⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hbase
    refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨hentry x ha, ?_⟩
    simpa only [d, map_inv] using hentry x⁻¹ hb
  let u₀ := (B).oppositeUnipotentPart F x
  let u : (B).oppositeUnipotentSubgroup F := ⟨u₀.val.val, ⟨u₀.val, u₀.property, rfl⟩⟩
  have hx : u.val * d = q l := congrArg Subtype.val (((B).oppositeDecomposition F).left_inv x)
  have hu : u.val ∈ D.base := by
    have he : u.val = q l * d⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hx
    rw [he]
    exact mul_mem hbase (inv_mem hd)
  let t₀ : D.base := ⟨d, hd⟩
  let t : M := ⟨D.lift t₀, by
    change q (D.lift t₀) ∈ (B).leviSubgroup F
    rw [D.projects]
    exact ⟨(B).oppositeLeviProjection F x, rfl⟩⟩
  have ht : t.val ∈ K := ⟨t₀, rfl⟩
  refine ⟨u, t, hu, ht, projection_injOn_lift_range hl.1
    (mul_mem (kpOppositeRadicalSection_mem_lift_range hD u hu) ht) ?_⟩
  rw [map_mul, projection_kpOppositeRadicalSection, show q t.val = d from D.projects t₀, hx]

private theorem inverse_diagonal_conj_mem_base
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (t : Fin (m + 1) → Fˣ)
    (ht : ∀ i j, i < j → LocalField.residueNormalizedAbsoluteValue F
      ((t i : F) / (t j : F)) ≤ 1) {u : G} (hu : u ∈ D.base)
    (hu' : u ∈ lowerTriangularSubgroup (m + 1) F) :
    (diagonalUnits t)⁻¹ * u * diagonalUnits t ∈ D.base := by
  let c := MulAut.conj (diagonalUnits t)⁻¹
  have hentry (x : G) (hx : x ∈ lowerTriangularSubgroup (m + 1) F)
      (hx' : ∀ i j, x i j ∈ O) (i j : Fin (m + 1)) : c x i j ∈ O := by
    change ((diagonalUnits t)⁻¹ * x * (diagonalUnits t)⁻¹⁻¹) i j ∈ O
    rw [inv_inv, ← map_inv, diagonalUnits_mul_mul_apply, Pi.inv_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [(mem_lowerTriangularSubgroup_iff x).mp hx i j hij, mul_zero, zero_mul]
      exact zero_mem O
    · rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact hx' i i
    · have hr : (t j : F) / (t i : F) ∈ O := by
        have hv : ((t j : F) / (t i : F)) ≤ᵥ (1 : F) :=
          LocalField.vle_of_residueNormalizedAbsoluteValue_le F (by simpa using ht j i hji)
        exact (Valuation.mem_integer_iff _ _).mpr (by
          simpa using (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) _ _).mp hv)
      have he : ((t i)⁻¹ : Fˣ) * x i j * (t j : F) = ((t j : F) / (t i : F)) * x i j := by
        simp only [Units.val_inv_eq_inv_val, div_eq_mul_inv]
        ring
      rw [he]
      exact mul_mem hr (hx' i j)
  change c u ∈ D.base.toSubgroup
  change u ∈ D.base.toSubgroup at hu
  rw [hD.1] at hu ⊢
  obtain ⟨he, he'⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hu
  exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
    ⟨hentry u hu' he, by rw [← map_inv]; exact hentry u⁻¹ (inv_mem hu') he'⟩

/-- Inverse conjugation by a weakly dominant central torus element takes the lifted
integral lower triangular group into the lifted integral level. -/
theorem inverse_conj_mem_lift_range_of_mem_liftedLower
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (z : Subgroup.center M)
    (hz : ∀ i j, i < j → LocalField.residueNormalizedAbsoluteValue F
      ((kpTorusCoordinates σ z.val i : F) / (kpTorusCoordinates σ z.val j : F)) ≤ 1)
    {l : σ.Extension} (hl : l ∈ L₀) : z.val.val⁻¹ * l * z.val.val ∈ K := by
  obtain ⟨u, t, hu, ht, rfl⟩ := exists_oppositeRadical_mul_torus_of_mem_liftedLower hD hl
  have hcomm : t.val * z.val.val = z.val.val * t.val :=
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp z.property) t)
  have he : z.val.val⁻¹ * (kpOppositeRadicalSection σ hn B u * t.val) * z.val.val =
      (z.val.val⁻¹ * kpOppositeRadicalSection σ hn B u * z.val.val) * t.val := by
    simp only [mul_assoc, hcomm]
  rw [he]
  refine mul_mem ?_ ht
  let a : M := z.val⁻¹
  have hc : a.val * kpOppositeRadicalSection σ hn B u * a.val⁻¹ ∈ K := by
    rw [conjugate_kpOppositeRadicalSection]
    apply kpOppositeRadicalSection_mem_lift_range hD
    change q (z.val.val⁻¹) * u.val * (q (z.val.val⁻¹))⁻¹ ∈ D.base
    rw [map_inv, inv_inv, ← diagonalUnits_kpTorusCoordinates σ z.val]
    exact inverse_diagonal_conj_mem_base hD _ hz hu
      (GeneralLinear.singletons_oppositeUnipotentSubgroup_le_lowerTriangular u.property)
  simpa only [a, Subgroup.coe_inv, inv_inv] using hc

/-- The lifted upper Iwahori is compact because it is a closed subset of the integral level. -/
theorem isCompact_kpLiftedUpperIwahori (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    @IsCompact σ.Extension D.topology (kpLiftedUpperIwahori σ D : Set σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact hD.compact_open.1.of_isClosed_subset (kpLiftedUpperIwahori σ D).isClosed
    (fun _ hx => hx.1)

/-- At a weakly dominant translate of an integral-fixed vector, averaging over the
integral radical produces an Iwahori-fixed vector. -/
theorem orbitMean_integralBorelRadical_mem_fixedVectors
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (z : Subgroup.center M)
    (hz : ∀ i j, i < j → LocalField.residueNormalizedAbsoluteValue F
      ((kpTorusCoordinates σ z.val i : F) / (kpTorusCoordinates σ z.val j : F)) ≤ 1) :
    letI := D.topology
    IsSmooth ρ → ∀ {v : V}, v ∈ fixedVectors ρ K →
      Compact.orbitMean (ρ.comp (N₀).subtype) (ρ z.val.val v) ∈ fixedVectors ρ I := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hρ v hv
  let w := ρ z.val.val v
  have ho : Compact.orbit (ρ.comp (N₀).subtype) w = Compact.orbit (ρ.comp (I).subtype) w := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u.val, integralBorelRadical_le_liftedUpperIwahori hD u.property⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val⁻¹ ∈ I := inv_mem i.property
      obtain ⟨l, hl, u, hu, he⟩ :=
        exists_liftedLowerTriangular_mul_borelRadical_of_mem_liftedUpperIwahori hD hi
      have hprod : i.val = u⁻¹ * l⁻¹ := by
        simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv he
      have hfix : ρ l⁻¹ w = w := by
        have hK := inverse_conj_mem_lift_range_of_mem_liftedLower hD z hz (inv_mem hl)
        have hx := hv ⟨_, hK⟩
        change ρ (z.val.val⁻¹ * l⁻¹ * z.val.val) v = v at hx
        change ρ l⁻¹ (ρ z.val.val v) = ρ z.val.val v
        rw [← Module.End.mul_apply, ← map_mul,
          show l⁻¹ * z.val.val = z.val.val * (z.val.val⁻¹ * l⁻¹ * z.val.val) by group,
          map_mul, Module.End.mul_apply, hx]
      refine ⟨⟨u⁻¹, inv_mem hu⟩, ?_⟩
      change ρ u⁻¹ w = ρ i.val w
      rw [hprod, map_mul, Module.End.mul_apply, hfix]
  have he : Compact.orbitMean (ρ.comp (N₀).subtype) w =
      Compact.orbitMean (ρ.comp (I).subtype) w := by
    unfold Compact.orbitMean
    rw [ho]
  change Compact.orbitMean (ρ.comp (N₀).subtype) w ∈ fixedVectors ρ I
  rw [he]
  exact Compact.averageMap_mem_fixedVectors ρ hρ _ (isCompact_kpLiftedUpperIwahori hD) w

section Haar

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a locally constant orbit in a complex representation, the Haar probability
integral of each scalar coefficient is the coefficient of the finite orbit mean. -/
theorem integral_apply_eq_apply_orbitMean
    (ρ : Representation ℂ H V) (hρ : ∀ x : V, IsLocallyConstant (fun k : H => ρ k x))
    (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (v : V) (ℓ : Module.Dual ℂ V) :
    (∫ k : H, ℓ (ρ k v) ∂μ) = ℓ (Compact.orbitMean ρ v) := by
  classical
  let : μ.IsMulRightInvariant := ⟨fun _ => Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have hint (x : V) : Integrable (fun k : H => ℓ (ρ k x)) μ :=
    ((hρ x).comp ℓ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : Module.Dual ℂ V :=
    { toFun := fun x => ∫ k : H, ℓ (ρ k x) ∂μ
      map_add' := by
        intro x y
        simp only [map_add]
        exact integral_add (hint x) (hint y)
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply, integral_smul] }
  have hA (k : H) : A (ρ k v) = A v := by
    change (∫ j : H, ℓ (ρ j (ρ k v)) ∂μ) = ∫ j : H, ℓ (ρ j v) ∂μ
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact integral_mul_right_eq_self (fun j : H => ℓ (ρ j v)) k
  let : Finite (Compact.orbit ρ v) := (hρ v).range_finite
  let : Fintype (Compact.orbit ρ v) := Fintype.ofFinite _
  have hfix : A (Compact.orbitMean ρ v) = ℓ (Compact.orbitMean ρ v) := by
    change (∫ k : H, ℓ (ρ k (Compact.orbitMean ρ v)) ∂μ) = _
    simp [Compact.orbitMean_invariant]
  have hx (x : Compact.orbit ρ v) : A x.val = A v := by
    obtain ⟨k, hk⟩ := x.property
    rw [← hk, hA]
  have hcard : (Fintype.card (Compact.orbit ρ v) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change A v = _
  rw [← hfix, Compact.orbitMean_eq_finiteMean]
  simp only [Compact.finiteMean, map_smul, map_sum, hx, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end Haar

end Langlands.KazhdanPatterson
