import Langlands.Covering.KazhdanPatterson.KPLeviCosetSums

/-! # The Euler factor of a covered Levi product -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open Correspondence Langlands.Unramified PadicField.TopologicalData
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

namespace CoverSphericalModel

variable {F G Z : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Group G] [Group Z] {r : ℕ} (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)

/-- A coefficient of a Levi block with the same compact means as a
spherical function for the given unramified parameter. -/
def HasKPLeviBlockCoefficient (φ : G → ℂ) (p : Eigenvalues (r+1)) : Prop :=
  ∃ (z : Fin (r+1) → ℂˣ) (ψ : G → ℂ), p = Eigenvalues.ofTuple z ∧
    KPSameCompactMeans M.κ.range φ ψ ∧ M.HasKPLatticeCoefficient z ψ

variable {k : ℕ} {m : Fin k → ℕ} {B C : Fin k → Type} [∀ i, Group (B i)] [∀ i, Group (C i)]
  (N : ∀ i, CoverSphericalModel (ValuativeRel.valuation F) (m i) (B i) (C i))
  (d : (Σ i, Fin (m i + 1)) ≃ Fin (r+1))

/-- Transformation rules for evaluation on the Levi. In the last rule the
ratio of half moduli accounts for normalized induction. -/
def HasKPLeviProduct (Φ : G → ℂ) (φ : ∀ i, B i → ℂ) : Prop :=
  ∃ (a : G → ℂ) (t : ∀ i, G → B i), a 1 = 1 ∧ (∀ i, t i 1 = 1) ∧
    Φ = (fun g => a g * ∏ i, φ i (t i g)) ∧
    (∀ f : ∀ i, B i → ℂ, (∀ i, f i = φ i ∨ (N i).IsSemiSpherical (f i)) →
      let P := fun g => a g * ∏ i, f i (t i g)
      (∀ (g : G) (u : M.κ.range), P (g * u) = P g) ∧
      ∀ (i : Fin k) (u : (N i).κ.range), ∃ v : M.κ.range, ∀ g, P (v.val * g) =
        a g * (∏ j ∈ Finset.univ.erase i, f j (t j g)) * f i (u.val * t i g)) ∧
    ∀ f : ∀ i, B i → ℂ, (∀ i, (N i).IsSemiSpherical (f i)) →
      let P := fun g => a g * ∏ i, f i (t i g)
      M.IsSemiSpherical P ∧ ∀ i j g,
        let b := kpLatticeBasis (d ⟨i,j⟩)
        let c := kpLatticeBasis j
        P (M.t b * g) = ((M.latticeModulus b / (N i).latticeModulus c : ℂˣ) : ℂ) *
          (a g * (∏ l ∈ Finset.univ.erase i, f l (t l g)) * f i ((N i).t c * t i g))

variable {M N d} {Φ : G → ℂ} {φ : ∀ i, B i → ℂ}
  {p : ∀ i, Eigenvalues (m i + 1)} [TopologicalSpace G] (K : OpenSubgroup G)

/-- Replace the blocks by their lattice functions and compute the
character of the resulting product, one coordinate at a time. -/
theorem HasKPLeviProduct.cosetSums (hK : M.κ.range = K.toSubgroup)
    (h : M.HasKPLeviProduct N d Φ φ) (hp : ∀ i, (N i).HasKPLeviBlockCoefficient (φ i) (p i)) :
    ∃ (z : ∀ i, Fin (m i+1) → ℂˣ) (Ψ : G → ℂ), (∀ i, p i = Eigenvalues.ofTuple (z i)) ∧
      KPSameCosetSums K Φ Ψ ∧ M.HasKPLatticeCoefficient (kpLeviTuple d z) Ψ := by
  choose z ψ hz hc hl using hp
  obtain ⟨a,t,ha,ht,rfl,htrans,hact⟩ := h
  have hs (i) := (hl i).2.1
  obtain ⟨hsemi,hpow⟩ := hact ψ hs
  refine ⟨z,(fun g => a g * ∏ i, ψ i (t i g)),hz,?_,
    hasKPLatticeCoefficient_of_levi d z M ?_ hsemi ?_⟩
  · apply KPSameCosetSums.of_levi K a t hc
    intro f hf
    have hft := htrans f (by
      intro i
      rcases hf i with hi|hi
      · exact Or.inl hi
      · exact Or.inr (hi.symm ▸ hs i))
    rw [hK] at hft
    exact hft
  · simp [ha,ht,fun i => (hl i).1]
  · intro i j g
    dsimp only at hpow ⊢
    have hval := (hl i).2.2 (kpLatticeBasis j) (t i g)
    rw [MonoidHom.mul_apply, kpLatticeCharacter_basis] at hval
    rw [hpow i j g, hval, ← Finset.prod_erase_mul _ (fun l => ψ l (t l g)) (Finset.mem_univ i)]
    simp only [div_eq_mul_inv, Units.val_inv_eq_inv_val, Units.val_mul]
    have hne := ((N i).latticeModulus (kpLatticeBasis j)).ne_zero
    field_simp

/-- Any parameter determined by matching sums with a lattice function
has the product Euler polynomial. -/
theorem HasKPLeviProduct.eulerPolynomial (hK : M.κ.range = K.toSubgroup)
    (h : M.HasKPLeviProduct N d Φ φ) (hp : ∀ i, (N i).HasKPLeviBlockCoefficient (φ i) (p i))
    {u : Eigenvalues (r+1)} (hu : ∀ Ψ z, KPSameCosetSums K Φ Ψ →
      M.HasKPLatticeCoefficient z Ψ → u = Eigenvalues.ofTuple z) :
    u.eulerPolynomial = ∏ i, (p i).eulerPolynomial := by
  obtain ⟨z,Ψ,hz,hs,hl⟩ := h.cosetSums K hK hp
  simp only [hu Ψ _ hs hl, kpLeviTuple_eulerPolynomial, hz]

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
/-- A normalized coefficient of any block with a spherical line and the
specified central character admits the comparison used in the product. -/
theorem hasKPLeviBlockCoefficient_of_standardParameter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (htame : (n : 𝓀[F]) ≠ 0) (hgen : HasKPStandardGenerators F r ϖ)
    (ρ : Representation ℂ σ.Extension V)
    (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y)
    (x : fixedVectors ρ D.lift.range) (L : Module.Dual ℂ V) (hx : L x = 1) :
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
      (N).HasKPLeviBlockCoefficient (fun g => L (ρ g x))
        (kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd
  obtain ⟨w,hw⟩ := Eigenvalues.ofTuple_surjective (r+1)
    (kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E)
  obtain ⟨P,hP,hc⟩ := exists_kpLeviSeries_corner hϖ hD hζ hn1 hA H c hH hσ E e he he'
    χt hε hunr htame hgen ρ hχ μ ha hd hw.symm
  obtain ⟨y,hy⟩ := hP.latticeCoefficient hϖ hD hζ hn1 hA H c hH hσ E e he he' χt hε hunr
  let τ := (P.principalSeries hn).obj.representation
  have hval : P.scalarAtIdentity hn y = 1 := by
    simpa using hy.1
  refine ⟨w,_,hw.symm,?_,hy⟩
  have hK' : (N).κ.range = K.toSubgroup := range_kpSphericalIntegralLift hD
  rw [hK']
  exact KPSameCompactMeans.of_corner_eq μ K hK ρ ha hd x L hx τ
    (P.isAdmissible_principalSeries hn) hP.2.2 y (P.scalarAtIdentity hn) hval hc

variable {k : ℕ} {m : Fin k → ℕ} {B C : Fin k → Type} [∀ i, Group (B i)] [∀ i, Group (C i)]
  {A : ∀ i, CoverSphericalModel (ValuativeRel.valuation F) (m i) (B i) (C i)}
  {d : (Σ i, Fin (m i + 1)) ≃ Fin (r+1)} {φ : ∀ i, B i → ℂ} {q : ∀ i, Eigenvalues (m i + 1)}

include he he' in
/-- Euler factorization for an ambient representation with a product
coefficient, assuming the comparison for each block. -/
theorem kpCoverStandardParameter_levi_eulerPolynomial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V)
    (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y)
    (x : fixedVectors ρ D.lift.range) (L : Module.Dual ℂ V) (hx : L x = 1)
    (h : (N).HasKPLeviProduct A d (fun g => L (ρ g x)) φ)
    (hq : ∀ i, (A i).HasKPLeviBlockCoefficient (φ i) (q i)) :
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
      (kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E).eulerPolynomial =
        ∏ i, (q i).eulerPolynomial := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd
  apply h.eulerPolynomial K (range_kpSphericalIntegralLift hD) hq
  intro Ψ w hs hw
  exact kpCoverStandardParameter_of_cosetSums hϖ hD hζ hn1 hA H c hH hσ E e he he'
    χt hε hunr ρ x L hχ hx hw μ ha hd hs

end Langlands.KazhdanPatterson
