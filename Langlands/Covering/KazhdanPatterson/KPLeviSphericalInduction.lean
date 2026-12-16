import Langlands.Covering.KazhdanPatterson.KPLeviModelCompatibility
import Langlands.Covering.KazhdanPatterson.KPTameExceptionalRealization

/-! # Spherical tensor presentation from normalized induction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel Conductor ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

/-- The ambient representation has a weighted map to the block tensor,
nonzero on `x`, with compatible lifts and support detection. -/
def HasSphericalTensorPresentation {F G Z : Type} [Field F] [ValuativeRel F] [Group G] [Group Z]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r k : ℕ} {l : Fin k → ℕ} {B C : Fin k → Type} [∀ i, Group (B i)] [∀ i, Group (C i)]
    (M : CoverSphericalModel (valuation F) r G Z)
    (N : ∀ i, CoverSphericalModel (valuation F) (l i) (B i) (C i))
    (d : (Σ i, Fin (l i+1)) ≃ Fin (r+1))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ξ : Representation ℂ G V) (ρ : ∀ i, Representation ℂ (B i) (W i)) (x : V) : Prop :=
  ∃ (P : Type) (_ : Group P) (J : KPLeviPresentation G B P),
    J.Compatible M N d ∧ J.DetectsOutside M N ∧ J.HasTensorMap ξ ρ x

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ} {hn : (n : F) ≠ 0} {ϖ : Fˣ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
local notation "B" => kpLeviShape l hs
variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (l i + 1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpLeviShape l hs) κ H c) σ (MonoidHom.id _)
    (((kpLeviShape l hs)).leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle (kpLeviShape l hs) κ H c i))}
  {hB : 0 < k}
local notation "C" => twistedBlockCocycle B κ H c
variable (hκ : ∀ (i : Fin k) (t v : Fin (l i + 1) → Fˣ),
    twistedBlockCocycle (kpLeviShape l hs) κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  {N : ∀ i, CoverSphericalModel (valuation F) (l i) (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension (Subgroup.center (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension)}
variable (hσ : ∀ t v : Fin (r+1) → Fˣ, σ (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [NeZero n]
  {π : ∀ i : Fin k,
    letI : TopologicalSpace (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension := (d i).topology
    GenuineSmoothRep.{0,0,0} (inl (twistedBlockCocycle (kpLeviShape l hs) κ H c i)) ε}
  {ω : Subgroup.center σ.Extension →* ℂˣ}
  {τ : letI := D.topology
    GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion (kpLeviShape l hs) σ) ε}
  (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hϖ : IsUniformizingElement (valuation F) ϖ)
  (χ : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hu : ∀ a : Subgroup.center σ.Extension, a.val ∈ D.lift.range → χ a = 1)
local notation "M" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χ hε hu
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ (hilbert_swap hζ hH)

include hκ in
/-- The spherical vector survives in normalized induction from a genuine
metaplectic tensor product. Its spherical presentation uses the standard
parabolic and the common power subgroup. -/
theorem IsGenuineMetaplecticTensorProduct.sphericalPresentation
    (ht : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA d hB π ω τ)
    (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (hN : ∀ i, (N i).IsKPSplitModel (d i) hn ε ϖ)
    (ξ : Representation ℂ σ.Extension V) (x : V) (hx : x ∈ fixedVectors ξ D.lift.range)
    (hz : ∀ a : Subgroup.center σ.Extension, ∀ v, ξ a.val v = (χ a : ℂ) • v) :
    letI : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    (∀ i, (π i).obj.IsIrreducible) →
    (∀ i, ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (π i).obj.representation (d i).lift.range) →
    (∀ i a v, (π i).obj.representation ((N i).ζ a) v = ((N i).χ a : ℂ) • v) →
    ∀ j : ξ.IntertwiningMap (((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation),
      j x ≠ 0 → HasSphericalTensorPresentation M N (B).indexEquiv ξ
        (fun i => (π i).obj.representation) x := by
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  intro hi hy hb j hj
  have hs' := hilbert_swap hζ hH
  have hM : (M).IsKPSplitModel D hn ε ϖ :=
    kpCoverSphericalModel_isKPSplitModel hD hζ hn1 hA H c hH hσ hϖ χ hε hu
  have ht' := ht.hasTensorMap_of_normalizedInduction hκ hs' h1 hD hd ξ x hx hi hy j hj
  have hc := kpInducingDiagram_compatible (m := m) (hA := hA) (hB := hB) hκ hs' hσ hM hN hr h1
    hD hd hn1 (hilbert_forall_eq_one_iff_exists_pow hζ hA hH) hz hb ht'
  have hl := KPLeviDiagram.hasBlockLifts (hs := hs) hD Δ M N hM.proj hM.level hM.degree
    (ambient_isKPLeviPowerMap B hn hA κ H c σ m hB hκ hs') le_rfl
  exact ⟨_,inferInstance,(Δ).presentation,hc,hl.detectsOutside (B).indexEquiv hζ hH N
    hD hn1 hA hσ hϖ ε χ hε hu hr h1 hc,ht'⟩

end Langlands.KazhdanPatterson
