import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPIntegralMonomialSplitting
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori

/-! # The finite-place comparison on the integral subgroup -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open IsDedekindDomain KTheory NumberField ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (p : HeightOneSpectrum (𝓞 K)) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "v" => (Sum.inl p : NumberFieldPlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K p).Completion
local notation "O" => (valuation F).integer
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r v
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "σ" => kpFinitePlaceLocalCocycle hζ p c hc ρ
local notation "Φ" => kpFinitePlaceCoverEquiv hζ p c hc ρ hJ s hs
local notation "φ" => kpFinitePlaceCoefficientEquiv hζ p
local notation "P" => steinbergPushoutCocycle (hc v) (ρ v)
local notation "P'" => steinbergPushoutCocycle (hc v) (kpFinitePlaceKernelCharacter hζ p ρ)
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) p
local notation "hB" => kpFinitePlace_rootsOfUnity_pow (n := n) p

omit [NeZero n] in
/-- The inverse of the tame degree is integral in the finite-place completion. -/
theorem kpFinitePlace_inv_degree_mem_integer (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) :
    (n : F)⁻¹ ∈ O := by
  rw [← kpNumberFieldIntegralRings_finite_eq p]
  have hv' : HeightOneSpectrum.adicAbv K p (n : K) = 1 := hv
  apply (mem_kpNumberFieldIntegralRings_iff_norm p _).mpr
  rw [norm_inv, ← map_natCast (algebraMap K F) n,
    KTheory.norm_algebraMap_finitePlaceCompletion, hv', inv_one]

omit [NeZero n] in
private theorem integralSubgroup_eq_tameLevel
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) :
    GeneralLinearGroup.integralSubgroup (Fin r) O = L := by
  rw [adelicTameLinearLevel, ite_eq_left hv, kpNumberFieldIntegralRings_finite_eq p]

/-- In the finite-place Bruhat coordinates, the section of the adelic integral level
agrees with the normalized section on monomial matrices. -/
theorem kpFinitePlaceCoverEquiv_sectionMap_of_integral_monomial
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) {g : GeneralLinear r F}
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin r) O)
    (hm : IsSpecialLinearMonomial (determinantEmbedding g)) :
    Φ (sectionMap ((D₀).localCocycle v) g) = sectionMap σ g := by
  have hJ' : J v = integralSpecialLinear (r + 1) O := by
    rw [hJ v hv, kpNumberFieldIntegralRings_finite_eq p]
  let j : integralSpecialLinear (r + 1) O →* J v := Subgroup.inclusion hJ'.ge
  let m : NormalizedTwoCocycle.MapData P P' (φ).toMonoidHom
      (MonoidHom.id (SpecialLinearGroup (Fin (r + 1)) F)) :=
    { cochain := fun _ => 1
      equivariant := fun _ _ => rfl
      compatible := fun a b => by
        change φ (P (a, b)) * 1 = 1 * 1 * P' (a, b)
        simp only [one_mul, mul_one]
        rfl }
  let S := m.toMonoidHom.comp ((s v).comp j)
  have hS (x : integralSpecialLinear (r + 1) O) : projection P' (S x) = x.val :=
    hs v (j x)
  let x : integralSpecialLinear (r + 1) O :=
    ⟨determinantEmbedding g, determinantEmbedding_mem_integral _ hg⟩
  have hb := integralSplitting_eq_bruhatSection_of_monomial («F» := F)
    n (projection_surjective P') hn
    (P').ker_projection_le_center ((P').ker_projection_pow n hB) S hS
    (kpFinitePlace_inv_degree_mem_integer p hv) x hm
  let e := steinbergKPCocycle_equiv («F» := F) (hc v)
    (kpFinitePlaceKernelCharacter hζ p ρ) n hn hB (kpFinitePlaceHilbertPairing hζ p) c
  change e.symm ⟨φ (1 : rootsOfUnity n K) * φ ((P).levelCochain (s v)
    (determinantEmbedding g)), g⟩ = sectionMap σ g
  apply (MulEquiv.symm_apply_eq e).mpr
  apply NormalizedTwoCocycle.Extension.ext
  · dsimp only [e]
    rw [steinbergKPCocycle_equiv_left, NormalizedTwoCocycle.Extension.sectionMap_left, one_mul,
      NormalizedTwoCocycle.Extension.sectionMap_right]
    rw [map_one, one_mul]
    have hco := CentralTwoCocycle.levelCochain_of_mem P (s v) (j x)
    refine (congrArg φ hco).trans ?_
    exact (mul_one (φ (s v (j x)).left)).symm.trans
      (congrArg NormalizedTwoCocycle.Extension.left hb)
  · rfl

/-- The local splitting obtained by transporting the adelic integral lift. -/
def kpFinitePlaceIntegralSplitData
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) : LocalSplitData (projection σ) :=
  let K₀ := GeneralLinearGroup.integralOpenSubgroup (Fin r) O
    (Valuation.isOpen_integer («v» := valuation F))
  let j : K₀ →* L := Subgroup.inclusion (integralSubgroup_eq_tameLevel (r := r) p hv).le
  LocalSplitData.ofPowerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn r)
    (σ).ker_projection_le_center ((σ).ker_projection_pow n hB) K₀
    ((Φ).toMonoidHom.comp (((D₀).levelLift v).comp j)) fun k =>
      kpFinitePlaceCoverEquiv_right hζ p c hc ρ hJ s hs ((D₀).levelLift v (j k))

local notation "D" => kpFinitePlaceIntegralSplitData hζ p c hc ρ hJ s hs

/-- The transported compact subgroup is exactly the image of the lifted integral level. -/
theorem kpFinitePlaceIntegralSplitData_lift_range
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) :
    (D hv).lift.range = ((D₀).liftedLevel v).map (Φ).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨k.val, (integralSubgroup_eq_tameLevel (r := r) p hv).ge k.property⟩, rfl⟩

/-- The transported level corresponds to the original lifted integral level. -/
theorem kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) (x : (σ).Extension) :
    (Φ).symm x ∈ (D₀).liftedLevel v ↔ x ∈ (D hv).lift.range := by
  rw [kpFinitePlaceIntegralSplitData_lift_range]
  constructor
  · intro hx
    exact ⟨_, hx, (Φ).apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    change (Φ).symm ((Φ) y) ∈ (D₀).liftedLevel v
    rwa [MulEquiv.symm_apply_apply]

/-- The transported integral splitting has the diagonal, permutation and upper unipotent
normalizations of the local Kazhdan–Patterson splitting. -/
theorem isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) :
    IsKPNormalizedIntegralSplitData σ (D hv) hn := by
  have hmono (k : (D hv).base) (hm : IsSpecialLinearMonomial (determinantEmbedding k.val)) :
      (D hv).lift k = sectionMap σ k.val :=
    kpFinitePlaceCoverEquiv_sectionMap_of_integral_monomial hζ p c hc ρ hJ s hs hv k.property hm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro k ⟨d, hd⟩
    apply hmono
    rw [hd, diagonalUnits_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding 1 d
  · rintro k ⟨w, hw⟩
    apply hmono
    rw [hw, permutation_eq_monomialRepresentative]
    exact isSpecialLinearMonomial_determinantEmbedding w 1
  · intro k hk
    let u : (BlockShape.singletons r).unipotentSubgroup F :=
      ⟨k.val, mem_singletons_unipotentSubgroup hk⟩
    let y := kpRadicalSection σ hn (BlockShape.singletons r) u
    have hy : projection σ y = k.val := projection_kpRadicalSection σ hn _ u
    have hyU : y ∈ @ClosedSemidirect.Triple.U _ _ (D hv).topology
        (kpParabolicTriple σ (D hv) hn (BlockShape.singletons r)) := ⟨u, rfl⟩
    have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    have hy₀ : (Φ).symm y ∈ (D₀).liftedLevel v := by
      obtain ⟨u₀, hu₀⟩ := kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent
        hζ c hc ρ hJ s hs p (D hv) hyU
      have hu₀' : u₀.val = k.val :=
        (projection_kpLocalUpperUnipotentLift D₀ hA v u₀).symm.trans
          ((congrArg NormalizedTwoCocycle.Extension.right hu₀).trans
            ((kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs p y).trans hy))
      have huL : u₀.val ∈ L := hu₀'.symm ▸ (integralSubgroup_eq_tameLevel (r := r) p hv).le k.property
      exact hu₀ ▸ kpLocalUpperUnipotentLift_mem_liftedLevel D₀ hA v hv u₀ huL
    have heq : (Φ).symm y = sectionMap ((D₀).localCocycle v) k.val := by
      apply NormalizedTwoCocycle.Extension.ext
      · exact (((D₀).mem_liftedLevel_iff v _).mp hy₀).1
      · exact (kpFinitePlaceCoverEquiv_symm_right hζ c hc ρ hJ s hs p y).trans hy
    have hylift : y = (D hv).lift k := (MulEquiv.symm_apply_eq Φ).mp heq
    exact hylift ▸ hyU

end Langlands.KazhdanPatterson.WeilHilbertSymbol
