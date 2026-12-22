import Langlands.Covering.KazhdanPatterson.KPLeviScalarProduct
import Langlands.Covering.KazhdanPatterson.KPLeviSplitLevel

/-! # Combining the spherical scalars of power blocks on a covered Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel Langlands.UnitaryOccurrence
open NormalizedTwoCocycle.Extension (projection)
open ProductDetection (powerBlockHom)
open scoped _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {B : BlockShape r}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hB : 0 < B.length)
local notation "C" => twistedBlockCocycle B κ H c
local notation "U" => powerFactorPreimage B n κ H c
local notation "J" => coveredLeviBlockInclusion B σ κ H c m
local notation "M" => leviPreimage B σ
local notation "K" => D.lift.range.comap (leviPreimage B σ).subtype
local notation "φ" => powerBlockHom B hA κ H c σ m hB

/-- On each power block, scalarity is tested on all pairs fixed by the
intersection with the block's lifted integral subgroup. -/
def HasScalarPowerBlocks (π : M →* (E →L[ℂ] E))
    (d : ∀ i, LocalSplitData (projection (C i))) : Prop :=
  ∀ i, HasScalarFixedPairs (π.comp ((J i).comp ((U) i).subtype))
    ((d i).lift.range.comap ((U) i).subtype)

variable {π : leviPreimage B σ →* (E →L[ℂ] E)} {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The product map reaches exactly the blockwise determinant-power subgroup.
Its level compatibility lets us apply the finite product lemma there. -/
theorem HasScalarPowerBlocks.on_power (h : HasScalarPowerBlocks m π d)
    (hl : IsKPBlockLevelMap d D φ) (g : M) (hg : g ∈ coveredLeviPowerSubgroup B n σ) :
    ScalarOnFixedPairs π K g := by
  rw [← powerBlockHom_range B hA κ H c σ m hB] at hg
  obtain ⟨x,rfl⟩ := hg
  let q := blockCoverPowerCoordinates B n κ H c
  let f := (φ).comp q.symm.toMonoidHom
  have he (i : Fin B.length) (z : (U) i) : f (Pi.mulSingle i z) = J i z.val :=
    coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n hA hB i z
  refine ScalarOnFixedPairs.of_product f (fun i => π.comp ((J i).comp ((U) i).subtype))
    (fun i => (d i).lift.range.comap ((U) i).subtype) (fun i z => congrArg π (he i z))
    ?_ h (q x)
  intro i v hv
  apply mem_fixedSpace.mpr
  intro z hz
  apply mem_fixedSpace.mp hv
  change J i z.val ∈ K
  rw [← he]
  apply hl
  intro j
  change ((Pi.mulSingle i z : ∀ i, (U) i) j).val ∈ (d j).lift.range
  by_cases hj : j = i
  · subst j; rw [Pi.mulSingle_eq_same]; exact hz
  · rw [Pi.mulSingle_eq_of_ne hj]; exact one_mem _

variable {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

include hA hB in
/-- At tame places scalarity of the individual power blocks suffices for
scalarity on the whole genuine Levi action. -/
theorem HasScalarPowerBlocks.levi [NeZero n] (h : HasScalarPowerBlocks m π d)
    (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
      C i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
    (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hg : ∀ a x, π (leviPreimageCoefficientInclusion B σ a) x = (ε.val a : ℂ) • x)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (h1 : KPMezoAssumptionOne n r c) (hr : 1 < r) (hres : (n : 𝓀[F]) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn) :
    HasScalarFixedPairs π K :=
  ScalarOnFixedPairs.of_levi_power m hA hκ hu hg hζ hH h1 hr hres hD
    (h.on_power m hA hB (powerBlockHom_isKPBlockLevelMap B m hA hB hD hn1 hd))

end Langlands.KazhdanPatterson
