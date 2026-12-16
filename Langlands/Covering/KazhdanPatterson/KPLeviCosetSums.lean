import Langlands.Covering.KazhdanPatterson.KPLeviCompactMeans
import Langlands.Representation.Whittaker.Algebraic

/-! # Transport of the ambient parameter by Levi products -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory
open Hecke.HeckeAlgebra.Corner (doubleCoset)

section Sums

variable {G : Type} [Group G] [TopologicalSpace G] (K : OpenSubgroup G)

/-- Equality of sums over the right cosets of each double coset, with the
quotient representatives used in compact Hecke operators. -/
def KPSameCosetSums (Φ Ψ : G → ℂ) : Prop :=
  ∀ (g : G) [Fintype (K ⧸ conjIntersectionSubgroup K g)],
    (∑ q : K ⧸ conjIntersectionSubgroup K g, Φ ((q.out : G) * g)) =
      ∑ q : K ⧸ conjIntersectionSubgroup K g, Ψ ((q.out : G) * g)

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type} [∀ i, Group (B i)]
    {U : ∀ i, Subgroup (B i)} {φ ψ : ∀ i, B i → ℂ}

/-- A pair of products of block coefficients, with a common weight. It
suffices that mixed products are right invariant and a left translation in
a single block can be implemented by left translation at ambient level. -/
theorem KPSameCosetSums.of_levi (a : G → ℂ) (t : ∀ i, G → B i)
    (h : ∀ i, KPSameCompactMeans (U i) (φ i) (ψ i))
    (htrans : ∀ (f : ∀ i, B i → ℂ), (∀ i, f i = φ i ∨ f i = ψ i) →
      let F := fun g => a g * ∏ i, f i (t i g)
      (∀ (g : G) (k : K), F (g * k) = F g) ∧
      ∀ (i : I) (u : U i), ∃ k : K, ∀ g, F (k.val * g) =
        a g * (∏ j ∈ Finset.univ.erase i, f j (t j g)) * f i (u.val * t i g)) :
    KPSameCosetSums K (fun g => a g * ∏ i, φ i (t i g)) (fun g => a g * ∏ i, ψ i (t i g)) := by
  intro g _
  let s := fun q : K ⧸ conjIntersectionSubgroup K g => (q.out : G) * g
  apply KPSameCompactMeans.sum_prod h (a ∘ s) (fun i => t i ∘ s)
  intro f hf i u
  obtain ⟨hr,hl⟩ := htrans f hf
  obtain ⟨k,hk⟩ := hl i u
  have hinv := kpCompactMean_invariant K g (Φ := fun x => a x * ∏ i, f i (t i x)) hr k
  simp only [hk] at hinv
  exact hinv

end Sums

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

namespace CoverSphericalModel

variable {F G Z : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Group G] [Group Z] {r : ℕ} (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hi : M.κ.range = K.toSubgroup)

include hi in
/-- The matrix coefficient and the spherical vector need only agree in
right coset sums. Realize the second function in the regular representation. -/
theorem cornerCharacter_eq_cartanSum_of_cosetSums {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (x : fixedVectors ρ K.toSubgroup) (L : Module.Dual ℂ V) (hx : L x = 1)
    {Φ : G → ℂ} (hs : KPSameCosetSums K (fun g => L (ρ g x)) Φ)
    {z : Fin (r+1) → ℂˣ} (hΦ : M.HasKPLatticeCoefficient z Φ)
    (μ : Measure G) [μ.IsHaarMeasure] (ha : IsAdmissible ρ)
    (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1) (b : SphericalDominantExponents r) :
    kpSphericalCornerCharacter μ ρ ha K hK hd (doubleCoset K hK μ (M.t (ofAdd b.val))) =
      M.cartanSum b (kpLatticeCharacter z * M.latticeModulus) := by
  let τ := Whittaker.rightTranslation ℂ G
  have hfix : Φ ∈ fixedVectors τ K.toSubgroup := by
    intro k
    have hk : k.val ∈ M.κ.range := hi.symm ▸ k.property
    obtain ⟨l, hl⟩ := hk
    funext g
    change Φ (g * k.val) = Φ g
    rw [← hl, hΦ.2.1.mul_κ]
  let y : fixedVectors τ K.toSubgroup := ⟨Φ,hfix⟩
  let P : Module.Dual ℂ (G → ℂ) := LinearMap.proj 1
  have hp (g : G) : P (τ g y) = Φ g := congrArg Φ (one_mul g)
  let t := M.t (ofAdd b.val)
  have := finite_quotient_conjIntersectionSubgroup K hK t
  let := Fintype.ofFinite (K ⧸ conjIntersectionSubgroup K t)
  rw [M.cartanSum_eq_finsum b K hi τ y P _ (fun g => (hp g).trans (congrFun hΦ.sphericalVector.2 g)),
    finsum_eq_sum_of_fintype, ← kpCompactMean_doubleCoset μ K hK ρ ha hd x L hx t, hs t]
  exact Finset.sum_congr rfl fun q _ => (hp _).symm

end CoverSphericalModel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ a : Subgroup.center σ.Extension, a.val ∈ D.lift.range → χt a = 1)

local notation "N" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr

include he he' in
/-- Determine a standard parameter by comparing compact sums with a
function satisfying the lattice coefficient law. -/
theorem kpCoverStandardParameter_of_cosetSums {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (x : fixedVectors ρ D.lift.range)
    (L : Module.Dual ℂ V) (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y)
    (hx : L x = 1) {Φ : σ.Extension → ℂ} (hΦ : (N).HasKPLatticeCoefficient z Φ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ)
      (hd : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1),
      KPSameCosetSums K (fun g => L (ρ g x)) Φ →
      kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E = Eigenvalues.ofTuple z := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd hsums
  let M := N
  have hw := hΦ.sphericalVector.1
  let χ := kpTupleCentralCharacter E e z
  have hu := kpTupleCentralCharacter_integral E e he he' z
  have hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ := by
    rw [show χ = kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) from rfl,
      kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
        (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hq := (LocalField.residueCardinality_eq e he he').trans
    E.canonicalTopologicalData.general_residueCardinality_eq
  apply eq_of_standardHeckeScalar_eq E
  intro i
  refine (kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha hd E i).trans ?_
  rw [← kpLinearStandardValue_eq hϖ χ hu E hq z hz i]
  unfold kpLinearStandardValue
  dsimp only
  split
  · rename_i hi
    let b := kpStandardExponent i hi
    have hc := M.cornerCharacter_eq_cartanSum_of_cosetSums K hK (range_kpSphericalIntegralLift hD)
      ρ x L hx hsums hΦ μ ha hd b
    have hs := kpTame_cartanSum_eq hD hζ hn1 hA H c hH hσ hϖ χt hε hunr χ hu z hz hw b
    have ht : M.t (ofAdd b.val) = sectionMap σ (diagonalUnits (kpStandardTuple r ϖ i ^ n)) := by
      rw [← uniformizerDiagonal_kpStandardExponent i hi]
      rfl
    rw [ht] at hc
    dsimp only at hs
    rw [show uniformizerDiagonal ϖ b.val = _ from uniformizerDiagonal_kpStandardExponent i hi] at hs
    rw [kpCoverStandardTest, map_smul, smul_eq_mul, hc]
    exact hs
  · rename_i hi
    have hil : i = Fin.last (r+1) := Fin.ext (by simp only [Fin.val_last]; omega)
    have hzcomm : ∀ a g, Commute ((Subgroup.center σ.Extension).subtype a) g :=
      fun a g => (Subgroup.mem_center_iff.mp a.property g).symm
    have hc := kpSphericalCornerCharacter_central μ K hK hzcomm ρ ha hd hχ M.tC
    rw [hil, kpCoverStandardTest_last]
    change (kpLatticeCharacter z * M.latticeModulus) (ofAdd 1) = χt M.tC at hw
    rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one] at hw
    exact hc.trans (congrArg Units.val (hw.symm.trans hz))

end Langlands.KazhdanPatterson
