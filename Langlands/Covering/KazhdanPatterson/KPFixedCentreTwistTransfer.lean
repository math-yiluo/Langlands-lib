import Langlands.Covering.KazhdanPatterson.KPFixedCentreExceptionalAlternative
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetPowerMatch
import Langlands.Covering.KazhdanPatterson.KPStarBlockCompatibilityProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoNormalizedTransferProof
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex

/-! # Transport of orbital matching under a change of determinant twist -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open GeneralLinear (determinant)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open HarmonicAnalysis UnitConjugation Filter _root_.Topology KTheory
attribute [local instance] trivialCoefficientAction
open private BlockStar.star_block_left from Langlands.Covering.KazhdanPatterson.KPStarBlockCompatibilityProof
variable {F : Type} [Field F] {r n : ℕ}
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c d : ℤ)
local notation "G" => GeneralLinear r F
local notation "T" => fun b => κ.pointwiseMul (determinantTwist H b)
local notation "E" => fun b => ((T) b).Extension

/-- Keep both coordinates fixed when changing the parameter in the
multiplication law. This is an equivalence of sets. -/
def kpTwistCoordinates : (E) c ≃ (E) d where
  toFun x := ⟨x.left,x.right⟩
  invFun x := ⟨x.left,x.right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Right translation by a matrix with power determinant has the same
formula in both extensions. -/
theorem kpTwistCoordinates.mul_of_power (x y : (E) c)
    (hy : y ∈ determinantPowerPreimage ((T) c) n) :
    kpTwistCoordinates κ H c d (x*y) = kpTwistCoordinates κ H c d x * kpTwistCoordinates κ H c d y := by
  obtain ⟨a,ha⟩ := (mem_determinantPowerSubgroup n r y.right).mp hy
  have hh : H (determinant x.right) (determinant y.right) = 1 := by
    rw [← ha,map_pow]
    exact Subtype.ext (H (determinant x.right) a).property
  apply NormalizedTwoCocycle.Extension.ext
  · simp only [kpTwistCoordinates, Equiv.coe_fn_mk, NormalizedTwoCocycle.Extension.mul_left,
      CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, hh, one_zpow]
  · rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (hn : (n : F) ≠ 0)

include hn in
/-- For any splitting on one side, a splitting on the other side for
which the coordinate bijection is a homeomorphism. -/
theorem kpTwistCoordinates.exists_split (D : LocalSplitData (projection ((T) c))) :
    ∃ R : LocalSplitData (projection ((T) d)),
      @IsHomeomorph _ _ D.topology R.topology (kpTwistCoordinates κ H c d) := by
  let e := kpTwistCoordinates κ H c d
  let U := D.base ⊓ determinantPowerOpenSubgroup n hn r
  let i : U →* D.base := Subgroup.inclusion (show U.toSubgroup ≤ D.base.toSubgroup from inf_le_left)
  let l := D.lift.comp i
  have hl (u : U) : l u ∈ determinantPowerPreimage ((T) c) n := by
    change projection ((T) c) (D.lift (i u)) ∈ determinantPowerSubgroup n r F
    rw [D.projects]
    exact u.property.2
  let s : U →* (E) d :=
    { toFun := fun u => e (l u)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; exact kpTwistCoordinates.mul_of_power κ H c d _ _ (hl v) }
  have hs (u : U) : projection ((T) d) (s u) = u.val := D.projects (i u)
  have hA (z : rootsOfUnity n F) : z ^ n = 1 := Subtype.ext z.property
  let R := LocalSplitData.ofPowerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn r)
    ((T) d).ker_projection_le_center (((T) d).ker_projection_pow n hA) U s hs
  refine ⟨R,?_⟩
  let := D.topology
  let := R.topology
  have := D.isTopologicalGroup
  have := R.isTopologicalGroup
  have hi : Filter.map i (𝓝 (1 : U)) = 𝓝 (1 : D.base) := by
    apply Filter.map_injective (m := (Subtype.val : D.base → G)) Subtype.val_injective
    rw [Filter.map_map]
    exact (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : U)).trans
      (D.base.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : D.base)).symm
  have hm (x : (E) c) : Filter.map e (𝓝 x) = 𝓝 (e x) := by
    rw [← map_mul_left_nhds_one x, ← map_mul_left_nhds_one (e x),
      D.nhds_one_eq_map_lift,R.nhds_one_eq_map_lift,← hi]
    simp only [Filter.map_map]
    congr 1
    funext u
    exact kpTwistCoordinates.mul_of_power κ H c d x _ (hl u)
  exact ⟨continuous_iff_continuousAt.mpr fun x => (hm x).le,
    isOpenMap_iff_nhds_le.mpr fun x => (hm x).ge, e.bijective⟩

variable [CharZero F]

/-- The determinant correction in the normalized star map exactly
cancels the dependence of the first coordinate on the twist. -/
theorem kpTwistCoordinates.star (x : G) :
    kpTwistCoordinates κ H c d (kpTwistedStarMap hn κ H c x) = kpTwistedStarMap hn κ H d x := by
  apply NormalizedTwoCocycle.Extension.ext
  · exact (BlockStar.star_block_left H c hn κ x).trans (BlockStar.star_block_left H d hn κ x).symm
  · exact (projection_kpTwistedStarMap hn κ H c x).trans (projection_kpTwistedStarMap hn κ H d x).symm

/-- Carry matching at determinant powers from any twist `d` to `c`. -/
theorem HasKPDetPowerTransfer.changeTwist (D : LocalSplitData (projection ((T) c)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (h : ∀ R, HasKPDetPowerTransfer hn κ H d R ε) : HasKPDetPowerTransfer hn κ H c D ε := by
  obtain ⟨R,hr⟩ := kpTwistCoordinates.exists_split κ H c d hn D
  let := D.topology
  let := R.topology
  let e : (E) c ≃ₜ (E) d :=
    ⟨kpTwistCoordinates κ H c d,hr.continuous,((Equiv.isHomeomorph_iff _).mp hr).2⟩
  intro φ ha hp
  let t := schwartzBruhatCompHomeomorph e.symm φ
  have ht : Distribution.IsAntiGenuine (inl ((T) d)) ε.val t := by
    intro z y
    have hz : e.symm (inl ((T) d) z * y) = inl ((T) c) z * e.symm y := by
      apply NormalizedTwoCocycle.Extension.ext
      · change (inl ((T) d) z * y).left = (inl ((T) c) z * e.symm y).left
        simp
        rfl
      · rfl
    change φ (e.symm (inl ((T) d) z * y)) = _
    rw [hz,ha]
    rfl
  obtain ⟨f,hf⟩ := h R t ht (fun y hy => hp (e.symm y) hy)
  refine ⟨f,?_⟩
  intro x hx ν hν hi
  rw [← hf x hx ν hν hi]
  congr 1
  unfold coverOrbitalIntegral
  apply MeasureTheory.integral_congr_ae
  filter_upwards with q
  rw [← kpTwistedStarMap_conj, ← kpTwistedStarMap_conj]
  exact congrArg φ (kpTwistCoordinates.star κ H d c hn _).symm

/-- Transfer on determinant powers in rank two for every determinant twist
and either parity of the degree, in the inverse Hilbert convention. -/
theorem HasKPDetPowerTransfer.rankTwo [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    ∀ (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)), HasKPDetPowerTransfer hn K H c D ε := by
  intro K D ε
  apply HasKPDetPowerTransfer.changeTwist K H c 0 hn D ε
  intro R φ ha _
  exact (kpRankTwoNormalizedTransfer F n hζ hn hA H hH hc ψ hψ R ε φ
    (fun a y => by rw [ha, Units.val_inv_eq_inv_val])).1

namespace KPTraceCoverData
open Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c₀ : ℤ} (C : KPTraceCoverData hζ 2 c₀)

/-- In rank two the local transfer needed when changing the second
auxiliary place is available at every finite place. -/
theorem HasSwitchingTransfer.rankTwo (S : KPLinearIndex K 1) (a b w : Global.FinitePlace K) :
    C.HasSwitchingTransfer S a b w := by
  intro v _ _
  let : CharZero (NumberField.HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨R⟩ := C.exists_twistedSplitting v
  exact ⟨R,HasKPDetPowerTransfer.rankTwo (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c₀
    (kpFinitePlace_natCast_ne_zero v) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_rootsOfUnity_pow v) rfl (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff) R
    (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)⟩

/-- The two-place version also needs no coprimality condition in rank two. -/
theorem HasExceptionalTransfer.rankTwo (S : KPLinearIndex K 1) (a b : Global.FinitePlace K) :
    C.HasExceptionalTransfer S a b :=
  fun v ha _ hv => HasSwitchingTransfer.rankTwo C S a b b v ha (Or.inr (Or.inr hv))

end KPTraceCoverData
end Langlands.KazhdanPatterson
