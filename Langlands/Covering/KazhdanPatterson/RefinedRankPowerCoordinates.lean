import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerPresentation
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Nested coordinates for determinant-power tuples in a rank family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape reindex)
open Geometric (BlockRefinement flattenedLeviProductEquiv flattenedLeviProductEquiv_apply)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) A)
  (e : ℕ) (H : Fˣ →* Fˣ →* A) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K (BlockShape.size (S i) j)
local notation "η₀" => fun k => K (BlockShape.size (B.flatten S) k)

/-- Rank transport for the determinant-power preimages of a rank family. -/
def rankPowerCongr {d d' : ℕ} (h : d = d') :
    determinantPowerPreimage ((G) d) e ≃* determinantPowerPreimage ((G) d') e := by
  subst d'
  exact MulEquiv.refl _

@[simp]
theorem rankPowerCongr_left {d d' : ℕ} (h : d = d')
    (x : determinantPowerPreimage ((G) d) e) :
    (rankPowerCongr K e H c h x).val.left = x.val.left := by
  subst d'
  rfl

theorem rankPowerCongr_right {d d' : ℕ} (h : d = d')
    (x : determinantPowerPreimage ((G) d) e) :
    (rankPowerCongr K e H c h x).val.right = reindex (finCongr h) x.val.right := by
  subst d'
  change x.val.right = _
  ext i j
  simp [GeneralLinear.reindex]

/-- Regroup the flattened tuple by the inner blocks, with the canonical
transports of their size indices. -/
def refinedRankPowerTuple :
    (∀ k, powerFactorPreimage (B.flatten S) e η₀ H c k) ≃*
      (∀ i j, powerFactorPreimage (S i) e ((η) i) H c j) :=
  (FiniteTensor.regroupGroup (fun k => powerFactorPreimage (B.flatten S) e η₀ H c k)
    (B.flattenBlockEquiv S)).trans (MulEquiv.piCongrRight fun i =>
      MulEquiv.piCongrRight fun j => rankPowerCongr K e H c (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩))

variable (hexp : ∀ a : A, a ^ e = 1)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id A) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
    (blockLeviCocycle (S i) (fun j => K (BlockShape.size (S i) j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id A)
    ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K (BlockShape.size (B.flatten S) k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id A)
    ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hFlat : 0 < (B.flatten S).length)

set_option maxHeartbeats 650000 in
/-- The two successive power presentations of a reindexed tuple agree
with its direct presentation in the flattened covered Levi. -/
theorem refinedRankPowerPresentation_eq
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (x : ∀ k, powerFactorPreimage (B.flatten S) e η₀ H c k) :
    ((localAmbientPowerPresentation B e κ H c ((G) r) m hexp hB).projection
      (refinedPowerFactor B e H c hexp S κ η mᵢ hS (refinedRankPowerTuple B S K e H c x))).val =
    ((localAmbientPowerPresentation (B.flatten S) e η₀ H c ((G) r) m₀ hexp hFlat).projection x).val := by
  apply localAmbientPowerPresentation_refine B e H c hexp S κ η η₀ ((G) r) m mᵢ m₀
    hB hS hFlat hm hmᵢ hm₀
  · intro q
    rcases q with ⟨i, j⟩
    change (x (B.flattenBlockEquiv S ⟨i, j⟩)).val.left =
      (rankPowerCongr K e H c (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
        (x (B.flattenBlockEquiv S ⟨i, j⟩))).val.left
    exact (rankPowerCongr_left K e H c (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
      (x (B.flattenBlockEquiv S ⟨i, j⟩))).symm
  · funext i j
    rw [flattenedLeviProductEquiv_apply]
    exact (rankPowerCongr_right K e H c (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
      (x (B.flattenBlockEquiv S ⟨i, j⟩))).symm

end Langlands.KazhdanPatterson
