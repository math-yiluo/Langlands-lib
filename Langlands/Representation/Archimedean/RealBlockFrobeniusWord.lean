import Langlands.Representation.Archimedean.RealBlockFrobeniusInStages
import Langlands.Representation.Archimedean.RealExponentDeformation
import Langlands.Representation.Archimedean.RealInductionStagesComposition

/-! # Compositions of real block Frobenius maps through a fixed slice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealBlockFrobeniusMap

open Langlands.LocalFactor.Archimedean
open InductionStages RealBlockPosition

/-- A finite succession of composable block Frobenius maps. -/
inductive FrobeniusWord (r : ℕ) : List RealBlock → List RealBlock → Type
  | nil (ds) : FrobeniusWord r ds ds
  | cons {ds es fs : List RealBlock} {p : ℕ} {ε : ℤ} {σ : ℂ} {μ : ℤ → ℂ}
      (h : IsBlockFrobData r ds es p ε σ μ) (w : FrobeniusWord r es fs) :
        FrobeniusWord r ds fs

namespace FrobeniusWord

variable {n r : ℕ} {pre post ds es : List RealBlock}

/-- The composite of the maps in their given order. -/
def toLinearMap : {ds es : List RealBlock} → FrobeniusWord r ds es → KFin r ds →ₗ[ℂ] KFin r es
  | _, _, .nil _ => LinearMap.id
  | _, _, .cons h w => w.toLinearMap.comp (blockFrobMap h)

theorem target_rank (w : FrobeniusWord r ds es) (hd : realRank ds = r) : realRank es = r := by
  induction w with
  | nil => exact hd
  | cons h _ ih => exact ih h.rank

theorem map_kRep (w : FrobeniusWord r ds es) (k : unitaryCompact ℝ r) (v : KFin r ds) :
    w.toLinearMap (kRep r ds k v) = kRep r es k (w.toLinearMap v) := by
  induction w with
  | nil => rfl
  | cons h _ ih =>
    simp only [toLinearMap, LinearMap.comp_apply]
    rw [kRep, blockFrobMap_rightTranslation, ← kRep, ih]

/-- The rotation positions and Fourier multipliers in the word. -/
def symbols : {ds es : List RealBlock} → FrobeniusWord r ds es → List (ℕ × (ℤ → ℂ))
  | _, _, .nil _ => []
  | _, _, .cons (p := p) (μ := μ) _ w => (p, μ) :: w.symbols

/-- Words with identical positions and symbols yield the same compact
profile on inputs with the same compact profile. -/
theorem eqOn_of_symbols {ds' es' : List RealBlock} (w : FrobeniusWord r ds es)
    (v : FrobeniusWord r ds' es') (h : w.symbols = v.symbols)
    {f : KFin r ds} {g : KFin r ds'}
    (hfg : Set.EqOn (g : Langlands.GeneralLinear r ℝ → ℂ) f (unitaryCompact ℝ r)) :
    Set.EqOn (v.toLinearMap g : Langlands.GeneralLinear r ℝ → ℂ) (w.toLinearMap f)
      (unitaryCompact ℝ r) := by
  induction w generalizing ds' es' with
  | nil =>
    cases v with
    | nil => exact hfg
    | cons => cases h
  | @cons _ _ _ p _ _ μ h₁ w ih =>
    cases v with
    | nil => cases h
    | @cons _ _ _ p' _ _ μ' h₂ v =>
      obtain ⟨hs, ht⟩ := List.cons.inj h
      have hp : p = p' := congrArg Prod.fst hs
      have hμ : μ = μ' := congrArg Prod.snd hs
      subst p'
      subst μ'
      exact ih v ht (RealExponentDeformation.blockFrobMap_eqOn h₁ h₂ hfg)

private theorem ambient_rank (hn : realRank pre + r + realRank post = n) {xs : List RealBlock}
    (hx : realRank xs = r) : realRank (pre ++ xs ++ post) = n := by
  simpa only [realRank_append', hx, Nat.add_assoc] using hn

/-- Extend each factor through the same surrounding blocks in the ambient rank. -/
def inStages (pre post : List RealBlock) (hn : realRank pre + r + realRank post = n) :
    {ds es : List RealBlock} → FrobeniusWord r ds es → realRank ds = r →
      FrobeniusWord n (pre ++ ds ++ post) (pre ++ es ++ post)
  | _, _, .nil _, _ => .nil _
  | _, _, .cons h w, hd =>
    .cons (h.inStages hd (ambient_rank hn h.rank)) (w.inStages pre post hn h.rank)

theorem symbols_inStages (w : FrobeniusWord r ds es)
    (hn : realRank pre + r + realRank post = n) (hd : realRank ds = r) :
    (w.inStages pre post hn hd).symbols =
      w.symbols.map fun (p, μ) => (realRank pre + p, μ) := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [inStages, symbols, List.map_cons, ih h.rank]

theorem sliceK_inStages (w : FrobeniusWord r ds es)
    (hn : realRank pre + r + realRank post = n) (hd : realRank ds = r)
    (ha : realRank pre + r ≤ n) (κ : unitaryCompact ℝ n) (F : KFin n (pre ++ ds ++ post)) :
    sliceK ha rfl (w.target_rank hd) κ ((w.inStages pre post hn hd).toLinearMap F) =
      w.toLinearMap (sliceK ha rfl hd κ F) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [inStages, toLinearMap, LinearMap.comp_apply]
    rw [ih h.rank, RealAmbientCanonicalCharacterBraid.sliceK_frob ha rfl hd h.rank h]

/-- Equality of the local composites gives equality of the ambient composites. -/
theorem inStages_congr {w v : FrobeniusWord r ds es} (h : w.toLinearMap = v.toLinearMap)
    (hn : realRank pre + r + realRank post = n) (hd : realRank ds = r) :
    (w.inStages pre post hn hd).toLinearMap = (v.inStages pre post hn hd).toLinearMap := by
  have ha : realRank pre + r ≤ n := by omega
  ext F : 1
  apply Subtype.ext
  refine eq_of_eqOn_unitaryCompact_of_mem_principalSeries
    ((w.inStages pre post hn hd).toLinearMap F).2.1.1
    ((v.inStages pre post hn hd).toLinearMap F).2.1.1 fun κ hκ => ?_
  let k : unitaryCompact ℝ n := ⟨κ, hκ⟩
  change ((w.inStages pre post hn hd).toLinearMap F : Langlands.GeneralLinear n ℝ → ℂ) k =
    ((v.inStages pre post hn hd).toLinearMap F : Langlands.GeneralLinear n ℝ → ℂ) k
  rw [← sliceK_apply_one ha rfl (w.target_rank hd) k ((w.inStages pre post hn hd).toLinearMap F),
    ← sliceK_apply_one ha rfl (v.target_rank hd) k ((v.inStages pre post hn hd).toLinearMap F),
    w.sliceK_inStages hn hd ha k, v.sliceK_inStages hn hd ha k, h]

variable {ds₀ es₀ : List RealBlock}

/-- If the local composite takes vectors of a stricter source model to a
stricter target model, its ambient composite agrees with induction of that
restricted map. The inclusions are inclusions of the actual functions. -/
def RealBlockFrobeniusWordInStagesStatement : Prop :=
  ∀ (w : FrobeniusWord r ds es) (hn : realRank pre + r + realRank post = n)
    (hd : realRank ds = r) (hd₀ : realRank ds₀ = r) (he₀ : realRank es₀ = r)
    (h₁ : KFin r ds₀ ≤ KFin r ds) (h₂ : KFin r es₀ ≤ KFin r es)
    (h₁' : KFin n (pre ++ ds₀ ++ post) ≤ KFin n (pre ++ ds ++ post))
    (h₂' : KFin n (pre ++ es₀ ++ post) ≤ KFin n (pre ++ es ++ post))
    (ha : realRank pre + r ≤ n)
    (T : KFin r ds₀ →ₗ[ℂ] KFin r es₀)
    (hk : ∀ k v, T (kRep r ds₀ k v) = kRep r es₀ k (T v)),
    Submodule.inclusion h₂ ∘ₗ T = w.toLinearMap ∘ₗ Submodule.inclusion h₁ →
    Submodule.inclusion h₂' ∘ₗ ind ha rfl he₀ hd₀ (ambient_rank hn he₀) T hk =
      (w.inStages pre post hn hd).toLinearMap ∘ₗ Submodule.inclusion h₁'

theorem realBlockFrobeniusWordInStages :
    RealBlockFrobeniusWordInStagesStatement (n := n) (r := r) (pre := pre) (post := post)
      (ds := ds) (es := es) (ds₀ := ds₀) (es₀ := es₀) := by
  intro w hn hd hd₀ he₀ h₁ h₂ h₁' h₂' ha T hk hT
  ext F : 1
  apply Subtype.ext
  refine eq_of_eqOn_unitaryCompact_of_mem_principalSeries
    (Submodule.inclusion h₂' (ind ha rfl he₀ hd₀ (ambient_rank hn he₀) T hk F)).2.1.1
    ((w.inStages pre post hn hd).toLinearMap (Submodule.inclusion h₁' F)).2.1.1
    fun κ hκ => ?_
  let k : unitaryCompact ℝ n := ⟨κ, hκ⟩
  change (ind ha rfl he₀ hd₀ (ambient_rank hn he₀) T hk F : Langlands.GeneralLinear n ℝ → ℂ) k =
    ((w.inStages pre post hn hd).toLinearMap (Submodule.inclusion h₁' F) :
      Langlands.GeneralLinear n ℝ → ℂ) k
  rw [ind_apply_unitaryCompact ha rfl he₀ hd₀ (ambient_rank hn he₀) hk F k,
    ← sliceK_apply_one ha rfl (w.target_rank hd) k,
    w.sliceK_inStages hn hd ha k, sliceK_inclusion ha rfl hd₀ hd h₁ h₁']
  exact congrArg (fun v : KFin r es => (v : Langlands.GeneralLinear r ℝ → ℂ) 1)
    (LinearMap.congr_fun hT (sliceK ha rfl hd₀ k F))

/-- Restrict the composite to the specified source and target subspaces. -/
def restrict (w : FrobeniusWord r ds es) (h₁ : KFin r ds₀ ≤ KFin r ds)
    (hmem : ∀ f : KFin r ds₀,
      (w.toLinearMap (Submodule.inclusion h₁ f) : Langlands.GeneralLinear r ℝ → ℂ) ∈
        KFin r es₀) :
    KFin r ds₀ →ₗ[ℂ] KFin r es₀ :=
  ((Submodule.subtype (KFin r es)).comp
    (w.toLinearMap.comp (Submodule.inclusion h₁))).codRestrict (KFin r es₀) hmem

theorem restrict_map_kRep (w : FrobeniusWord r ds es) (h₁ : KFin r ds₀ ≤ KFin r ds)
    (hmem : ∀ f : KFin r ds₀,
      (w.toLinearMap (Submodule.inclusion h₁ f) : Langlands.GeneralLinear r ℝ → ℂ) ∈
        KFin r es₀) (k : unitaryCompact ℝ r) (f : KFin r ds₀) :
    w.restrict h₁ hmem (kRep r ds₀ k f) = kRep r es₀ k (w.restrict h₁ hmem f) := by
  apply Subtype.ext
  rw [coe_kRep]
  change (w.toLinearMap (Submodule.inclusion h₁ (kRep r ds₀ k f)) :
    Langlands.GeneralLinear r ℝ → ℂ) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℝ) (k : Langlands.GeneralLinear r ℝ)
        (w.toLinearMap (Submodule.inclusion h₁ f) : Langlands.GeneralLinear r ℝ → ℂ)
  rw [inclusion_map_kRep, w.map_kRep, coe_kRep]

/-- A local landing of a Frobenius composite persists through surrounding blocks. -/
theorem mem_inStages (w : FrobeniusWord r ds es)
    (hn : realRank pre + r + realRank post = n)
    (hd : realRank ds = r) (hd₀ : realRank ds₀ = r) (he₀ : realRank es₀ = r)
    (h₁ : KFin r ds₀ ≤ KFin r ds) (h₂ : KFin r es₀ ≤ KFin r es)
    (h₁' : KFin n (pre ++ ds₀ ++ post) ≤ KFin n (pre ++ ds ++ post))
    (h₂' : KFin n (pre ++ es₀ ++ post) ≤ KFin n (pre ++ es ++ post))
    (hmem : ∀ f : KFin r ds₀,
      (w.toLinearMap (Submodule.inclusion h₁ f) : Langlands.GeneralLinear r ℝ → ℂ) ∈
        KFin r es₀) (F : KFin n (pre ++ ds₀ ++ post)) :
    ((w.inStages pre post hn hd).toLinearMap (Submodule.inclusion h₁' F) :
      Langlands.GeneralLinear n ℝ → ℂ) ∈ KFin n (pre ++ es₀ ++ post) := by
  have ha : realRank pre + r ≤ n := by omega
  have heq := realBlockFrobeniusWordInStages w hn hd hd₀ he₀ h₁ h₂ h₁' h₂' ha
    (w.restrict h₁ hmem) (w.restrict_map_kRep h₁ hmem) (by ext f : 1; rfl)
  have hval := LinearMap.congr_fun heq F
  simp only [LinearMap.comp_apply] at hval
  rw [← hval]
  exact (ind ha rfl he₀ hd₀ (ambient_rank hn he₀)
    (w.restrict h₁ hmem) (w.restrict_map_kRep h₁ hmem) F).2

end FrobeniusWord
end Langlands.Archimedean.RealBlockFrobeniusMap
