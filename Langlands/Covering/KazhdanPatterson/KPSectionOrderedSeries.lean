import Langlands.Covering.KazhdanPatterson.KPSectionFlagSpan
import Langlands.Covering.KazhdanPatterson.KPSectionCellInducing
import Langlands.Covering.KazhdanPatterson.KPSphericalCoverRecursion
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSeries
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof

/-! # Ordered inducing characters and spherical generation at Iwahori level -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

local notation "L" => Multiplicative (Fin (m+1) → ℤ)
local notation "π" => (P.principalSeries hn).obj.representation
local notation "J" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)

namespace KPPrincipalSeriesCharacter

/-- The coordinates of a principal series on the power section at a uniformizer. -/
def sectionTuple (ϖ : Fˣ) (i : Fin (m+1)) : ℂˣ :=
  P.centralCharacter (kpSectionCellCoordinate σ H c hσ ϖ i)

theorem sectionTuple_lattice (ϖ : Fˣ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (b : L) :
    P.centralCharacter (kpTorusPowerSection σ H c n hA hσ
      (uniformizerDiagonal ϖ (toAdd b))) = kpLatticeCharacter (P.sectionTuple H c hσ ϖ) b := by
  have he : uniformizerDiagonal ϖ (toAdd b) =
      ∏ i : Fin (m+1), uniformizerDiagonal ϖ (Pi.single i 1) ^ toAdd b i := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp [uniformizerDiagonal]
    · intro i _ hij
      simp [uniformizerDiagonal, Pi.single_eq_of_ne hij.symm]
    · simp
  change (P.centralCharacter.comp (kpTorusPowerSection σ H c n hA hσ))
    (uniformizerDiagonal ϖ (toAdd b)) = ∏ i, P.sectionTuple H c hσ ϖ i ^ toAdd b i
  rw [he, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow]
  rfl

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hP : P.IsCanonicalTame σ D c)

set_option maxHeartbeats 1400000 in
include hD hn1 hH hϖ hP in
/-- For a canonical tame inducing character with nondecreasing parameter
norms, every subrepresentation containing the spherical line contains all
upper-Iwahori invariants. -/
theorem contains_iwahori_of_ordered
    (hord : Monotone fun i => ‖(P.sectionTuple H c hσ ϖ i : ℂ)‖) :
    letI := D.topology
    ∀ S : Subrepresentation π, fixedVectors π D.lift.range ≤ S.toSubmodule →
      fixedVectors π J ≤ S.toSubmodule := by
  let := D.topology
  intro S hS
  have hA : ∀ a : rootsOfUnity n F, a ^ n = 1 := fun a => Subtype.ext a.property
  have hskew := hilbertNormResiduePairing_skew hζ hH
  obtain ⟨x, hx⟩ := (KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σ D hn H c
    hA hσ hskew (Nat.succ_pos m) hD P hP).exists
  have hx0 : x.val ≠ 0 := by
    intro he
    have ht : P.scalarAtIdentity hn x.val = 1 := hx
    rw [he, map_zero] at ht
    exact zero_ne_one ht
  let χt := P.centralCharacter.comp (kpCentreToTorus σ)
  have hχ := P.hasScalarCharacter_of_centre σ D hn ε χt (fun _ => rfl)
  have hε (a) : χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a := P.coefficient a
  have hunr (a : Subgroup.center σ.Extension) (ha : a.val ∈ D.lift.range) : χt a = 1 :=
    Units.ext (smul_left_injective ℂ hx0 ((hχ a x).symm.trans
      ((show π a.val x = x.val from x.property ⟨_, ha⟩).trans (one_smul ℂ x.val).symm)))
  let N := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
  let t := P.sectionTuple H c hσ ϖ
  let z := kpLatticeCharacter t
  have hs := P.scalarValue_isSemiSpherical hD hζ hn1 hA H c hH hσ hϖ χt hε hunr
    hP x x.property (fun a => hχ a x)
  have ho := ord_eq_one_of_isUniformizingElement hϖ
  have ht := P.scalarValue_lattice_mul hn H c hA hσ N rfl rfl ho t
    (P.sectionTuple_lattice H c hσ ϖ hA) x
  have hw : (z * N.latticeModulus) (ofAdd 1) = N.χ N.tC := by
    have h := hs.ζ_mul N.tC 1
    change P.scalarValue hn x (N.ζ N.tC * 1) = (N.χ N.tC : ℂ) * P.scalarValue hn x 1 at h
    rw [N.ζ_tC, ht, hx, mul_one, mul_one] at h
    exact Units.ext h
  have hz : z (ofAdd 1) = N.χ N.tC := by
    rw [MonoidHom.mul_apply, N.latticeModulus_one, mul_one] at hw
    exact hw
  have hz' (i) : Longest.coord z i = (t i : ℂ) := by
    change ((∏ j, t j ^ (Pi.single i (1 : ℤ) : Fin (m+1) → ℤ) j : ℂˣ) : ℂ) = _
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hm : Monotone fun i => ‖Longest.coord z i‖ := by simp_rw [hz']; exact hord
  have hr := kpCover_recursion hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
  refine Longest.contains_fixed_of_ordered hD hA hσ hskew hP N rfl hr ho z hz hm
    S x (hS x.property) x.property ?_
  funext g
  rw [N.eq_mul_sphericalVector _ hw hs ht g, hx, one_mul]

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
