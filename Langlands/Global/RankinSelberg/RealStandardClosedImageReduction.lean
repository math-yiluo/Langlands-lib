import Langlands.Global.RankinSelberg.RealAscendingSurjectiveQuotient
import Langlands.Global.RankinSelberg.RealStandardClosedScalarInclusion
import Langlands.Representation.Archimedean.RealPrincipalSeriesClosedImageAt
import Langlands.Representation.Archimedean.SmoothUnitsIntertwinerLie

/-! # From closed standard-block images to closed scalar principal-series images -/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean Topology
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open DerivativeSmoothVectors RealPrincipalSeries RealPrincipalSeriesHilbert

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

universe uV

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "K" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "I" n:max => matrixModel ℝ n
local notation "V₀" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation "P" rank:max ds:max => RealStandardCompactBanach.representation (n := rank) ds
local notation "D" n:max ds:max => DerivativeSmoothVectors (I n) (P n ds)
local notation "j" rank:max ds:max => compactFiniteEquiv (n := rank) ds
local notation "act" rank:max ds:max =>
  DerivativeSmoothVectors.representation (I rank) (P rank ds)

private theorem exists_compactFiniteMap {n : ℕ} {ds es : List RealBlock}
    (T : D n ds →L[ℂ] D n es) (hT : ∀ g v, T ((act n ds) g v) = (act n es) g (T v)) :
    ∃ B : V₀ n ds →ₗ[ℂ] V₀ n es,
      (∀ v, ((j n es) (B v)).val = T ((j n ds) v).val) ∧
      (∀ k v, B (realStandardRep n ds k v) = realStandardRep n es k (B v)) ∧
      (∀ X : M n, ∀ v, B (realStandardLie n ds (1 ⊗ₜ[ℝ] X) v) =
        realStandardLie n es (1 ⊗ₜ[ℝ] X) (B v)) := by
  let KFin (ws : List RealBlock) := smoothKFinite ℝ n (P n ws)
  let ρ : Representation ℂ (K n) (D n ds) := (act n ds).comp Unitary.toUnits
  let σ : Representation ℂ (K n) (D n es) := (act n es).comp Unitary.toUnits
  let A : ρ.IntertwiningMap σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ σ T.toLinearMap fun k v => hT (Unitary.toUnits k) v
  let a : KFin ds →ₗ[ℂ] KFin es := (T.toLinearMap.comp (KFin ds).subtype).codRestrict
    (KFin es) fun v => (show FiniteVectors.IsFiniteVector _ _ from v.prop).map A
  let B : V₀ n ds →ₗ[ℂ] V₀ n es := (j n es).symm.toLinearMap.comp (a.comp (j n ds).toLinearMap)
  have hB (v : V₀ n ds) : ((j n es) (B v)).val = T ((j n ds) v).val :=
    congrArg Subtype.val ((j n es).apply_symm_apply (a ((j n ds) v)))
  refine ⟨B, hB, ?_, ?_⟩
  · intro k v
    apply (Subtype.val_injective.comp (j n es).injective)
    change ((j n es) (B (realStandardRep n ds k v))).val =
      ((j n es) (realStandardRep n es k (B v))).val
    rw [hB]
    have h₁ := (isSmoothGKIntertwiner_compactFiniteEquiv (n := n) ds).1 k v
    have h₂ := (isSmoothGKIntertwiner_compactFiniteEquiv (n := n) es).1 k (B v)
    change ((j n ds) (realStandardRep n ds k v)).val = _ at h₁
    change ((j n es) (realStandardRep n es k (B v))).val = _ at h₂
    rw [h₁, h₂]
    change T ((act n ds) (Unitary.toUnits k) ((j n ds) v).val) =
      (act n es) (Unitary.toUnits k) ((j n es) (B v)).val
    rw [hT, hB]
  · intro X v
    apply (Subtype.val_injective.comp (j n es).injective)
    change ((j n es) (B (realStandardLie n ds (1 ⊗ₜ[ℝ] X) v))).val =
      ((j n es) (realStandardLie n es (1 ⊗ₜ[ℝ] X) (B v))).val
    rw [hB]
    have h₁ := (isSmoothGKIntertwiner_compactFiniteEquiv (n := n) ds).2 X v
    have h₂ := (isSmoothGKIntertwiner_compactFiniteEquiv (n := n) es).2 X (B v)
    change ((j n ds) (realStandardLie n ds (1 ⊗ₜ[ℝ] X) v)).val = _ at h₁
    change ((j n es) (realStandardLie n es (1 ⊗ₜ[ℝ] X) (B v))).val = _ at h₂
    rw [h₁, h₂]
    change T (operator (I n) (P n ds) X ((j n ds) v).val) =
      operator (I n) (P n es) X ((j n es) (B v)).val
    rw [hB]
    exact smoothUnitsIntertwinerLie (M n) _ _ (P n ds) (P n es)
      (isContinuousRepresentation ds) (isContinuousRepresentation es) T hT X ((j n ds) v).val

/-- A closed standard-block presentation of a specified algebraic module. -/
def RealStandardClosedImageFor (r : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K (r + 1)) V) (π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ (ds es : List RealBlock) (q : V₀ (r + 1) ds →ₗ[ℂ] V) (B : V →ₗ[ℂ] V₀ (r + 1) es),
      realRank ds = r + 1 ∧ realRank es = r + 1 ∧ Function.Surjective q ∧ Function.Injective B ∧
      IsRealStandardIntertwiner (r + 1) ρ π ds q ∧ IsRealStandardEmbedding (r + 1) ρ π es B ∧
      ∃ T : D (r + 1) ds →L[ℂ] D (r + 1) es,
        IsClosed (Set.range T) ∧ ∀ v, T ((j (r + 1) ds) v).val = ((j (r + 1) es) (B (q v))).val

/-- A closed standard-block presentation for each irreducible at a specified rank. -/
def RealStandardClosedImageAt (r : ℕ) : Prop :=
  ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K (r + 1)) V) (π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsRealGKModule (r + 1) ρ π → IsIrreducibleGKModule ρ π → IsAdmissibleGKModule ρ →
      RealStandardClosedImageFor r ρ π

/-- A closed standard-block image exists at every positive rank. -/
def RealStandardClosedImageStatement : Prop := ∀ r, RealStandardClosedImageAt.{uV} r

set_option maxHeartbeats 1500000 in
theorem realPrincipalSeriesClosedImageFor_of_standardClosedImageFor (r : ℕ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (K (r + 1)) V} {π : (ℂ ⊗[ℝ] M (r + 1)) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : RealStandardClosedImageFor r ρ π) : RealPrincipalSeriesClosedImageFor r ρ π := by
  let n := r + 1
  obtain ⟨ds, es, q, B, hds, hes, hqSurj, hBInj, hq, hB, T, hTc, hT⟩ := h
  let cs := ascendingCharacters ds
  let fs := positionCharacters n es
  let xs := cs.map RealBlock.character
  let ys := fs.map RealBlock.character
  have hcs : cs.length = n := by
    rw [← realRank_map_character, show cs.map RealBlock.character = ascendingExpand ds from rfl,
      realRank_ascendingExpand, hds]
  have hfs : fs.length = n := length_positionCharacters n es
  obtain ⟨Q, hQs, hQG, hQfin⟩ := (show SurjectiveSmoothStandardQuotient r xs ds from
    realAscendingSurjectiveQuotient r ds hds)
  obtain ⟨J, hJc, hJG, _⟩ := realStandardClosedScalarInclusion n es hes
  obtain ⟨q₀, hq₀, hq₀K, hq₀X⟩ := exists_compactFiniteMap Q hQG
  obtain ⟨J₀, hJ₀, hJ₀K, hJ₀X⟩ := exists_compactFiniteMap J hJG
  have hq₀s : Function.Surjective q₀ := by
    intro v
    obtain ⟨w, hw⟩ := hQfin v
    exact ⟨w, (Subtype.val_injective.comp (j n ds).injective) ((hq₀ w).trans hw)⟩
  have hJ₀i : Function.Injective J₀ := by
    intro v w hv
    apply (Subtype.val_injective.comp (j n es).injective)
    apply hJc.injective
    change J ((j n es) v).val = J ((j n es) w).val
    rw [← hJ₀, ← hJ₀, hv]
  let q' := q.comp q₀
  let B' := J₀.comp B
  have hq' : IsRealStandardIntertwiner n ρ π xs q' := by
    constructor
    · intro k v
      let κ := (orthogonalCompactEquiv n).symm k
      have hκ : Unitary.toUnits κ = k.val := congrArg Subtype.val ((orthogonalCompactEquiv n).apply_symm_apply k)
      have hv : (realStandardRep n xs κ v).val = Whittaker.rightTranslation ℂ (G n) k.val v.val := by
        rw [realStandardRep_apply_coe, hκ]
      refine ⟨hv ▸ (realStandardRep n xs κ v).prop, ?_⟩
      have he : (⟨_, hv ▸ (realStandardRep n xs κ v).prop⟩ : V₀ n xs) = realStandardRep n xs κ v :=
        Subtype.ext hv.symm
      rw [he]
      change q (q₀ (realStandardRep n xs κ v)) = ρ κ (q (q₀ v))
      rw [hq₀K]
      exact hq.map_realStandardRep κ (q₀ v)
    · intro X v
      have hv := realStandardLie_one_tmul_apply_coe n xs X v
      refine ⟨hv ▸ (realStandardLie n xs (1 ⊗ₜ[ℝ] X) v).prop, ?_⟩
      have he : (⟨_, hv ▸ (realStandardLie n xs (1 ⊗ₜ[ℝ] X) v).prop⟩ : V₀ n xs) =
          realStandardLie n xs (1 ⊗ₜ[ℝ] X) v := Subtype.ext hv.symm
      rw [he]
      change q (q₀ (realStandardLie n xs (1 ⊗ₜ[ℝ] X) v)) = π (1 ⊗ₜ[ℝ] X) (q (q₀ v))
      rw [hq₀X]
      exact hq.map_realStandardLie _ (q₀ v)
  have hB' : IsRealStandardEmbedding n ρ π ys B' := by
    constructor
    · intro k v
      let κ := (orthogonalCompactEquiv n).symm k
      have hκ : Unitary.toUnits κ = k.val := congrArg Subtype.val ((orthogonalCompactEquiv n).apply_symm_apply k)
      have hb : B (ρ κ v) = realStandardRep n es κ (B v) := by
        apply Subtype.ext
        rw [realStandardRep_apply_coe, hκ]
        exact hB.1 k v
      change (J₀ (B (ρ κ v))).val = _
      rw [hb, hJ₀K, realStandardRep_apply_coe, hκ]
      rfl
    · intro X v
      have hb : B (π (1 ⊗ₜ[ℝ] X) v) = realStandardLie n es (1 ⊗ₜ[ℝ] X) (B v) :=
        Subtype.ext ((hB.2 X v).trans (realStandardLie_one_tmul_apply_coe n es X (B v)).symm)
      change (J₀ (B (π (1 ⊗ₜ[ℝ] X) v))).val = _
      rw [hb, hJ₀X, realStandardLie_one_tmul_apply_coe]
      rfl
  refine ⟨cs, fs, q', B', hcs, hfs, hqSurj.comp hq₀s, hJ₀i.comp hBInj, hq', hB',
    J.comp (T.comp Q), ?_, ?_⟩
  · have he : Set.range (J.comp (T.comp Q)) = J '' Set.range T := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨T (Q w), ⟨Q w, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨w, rfl⟩ := hQs z
        exact ⟨w, rfl⟩
    change IsClosed (Set.range (J.comp (T.comp Q)))
    rw [he]
    exact hJc.isClosedMap _ hTc
  · intro w
    change J (T (Q ((j n xs) w).val)) = ((j n ys) (J₀ (B (q (q₀ w))))).val
    rw [← hq₀, hT, hJ₀]

theorem realPrincipalSeriesClosedImageAt_of_standardClosedImageAt (r : ℕ)
    (h : RealStandardClosedImageAt.{uV} r) : RealPrincipalSeriesClosedImageAt.{uV} r :=
  fun V _ _ ρ π hgk hirr hadm => realPrincipalSeriesClosedImageFor_of_standardClosedImageFor r (h V ρ π hgk hirr hadm)

theorem realPrincipalSeriesClosedImage_of_standardClosedImage (h : RealStandardClosedImageStatement.{uV}) :
    RealPrincipalSeriesClosedImageStatement.{uV} :=
  fun r => realPrincipalSeriesClosedImageAt_of_standardClosedImageAt r (h r)

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
