import Langlands.Covering.KazhdanPatterson.KPFixedCentreWindowCoefficient
import Langlands.Covering.KazhdanPatterson.KPDeterminantWindow
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Intertwining.PQCompositionHaarReduction

/-! # Compact supercusp tests on a finite central cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open MeasureTheory BaseChange HarmonicAnalysis TopologicalSpace
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl projection_surjective)
open Jacquet.Localization (IsLimitOfCompactSubgroups)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
local notation "E" => σ.Extension
local notation "Z" => Subgroup.center E
local notation "Q" => E ⧸ Z
local notation "o" => kpDeterminantOrder σ
local notation "W" => kpDeterminantWindow σ

include hn in
omit [NeZero n] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An injective lift onto the radical coincides with the canonical splitting. -/
theorem eq_kpRadicalSection_range (B : BlockShape r) (N : Subgroup E)
    (hN : N.map (projection σ) = B.unipotentSubgroup F) (hi : Set.InjOn (projection σ) N) :
    N = (kpRadicalSection σ hn B).range := by
  have surj (u : B.unipotentSubgroup F) : ∃ x ∈ N, projection σ x = u.val := by
    change u.val ∈ N.map (projection σ)
    exact hN.symm ▸ u.property
  choose s hs hp using surj
  let φ : B.unipotentSubgroup F →* E :=
    { toFun := s
      map_one' := hi (hs 1) N.one_mem ((hp 1).trans (map_one _).symm)
      map_mul' u v := hi (hs _) (N.mul_mem (hs u) (hs v)) (by rw [hp, map_mul, hp, hp]; rfl) }
  let U := blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
  have he : φ = kpRadicalSection σ hn B := congrArg Subtype.val (U.uniq ⟨φ, hp⟩)
  rw [← he]
  ext x
  constructor
  · intro hx
    have hu : projection σ x ∈ B.unipotentSubgroup F := by rw [← hN]; exact ⟨x, hx, rfl⟩
    exact ⟨⟨_, hu⟩, hi (hs _) hx (hp _)⟩
  · rintro ⟨u, rfl⟩
    exact hs u

/-- Quasicuspidality kills the two-sided integrals of the cut-off coefficient
for every injective lift of every proper standard unipotent radical. -/
theorem isCoverSupercuspForm_kpWindowCoefficient (hr : 0 < r) (hqc : IsKPQuasicuspidal σ D hn ρ) :
    letI := D.topology
    ∀ [MeasurableSpace E] [BorelSpace E], IsSmooth ρ → ∀ (ℓ : SmoothDual ρ) (v : V),
      IsCoverSupercuspForm σ (kpWindowCoefficient o (r*n) ρ ℓ v) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have : SecondCountableTopology E := localSplit_secondCountableTopology σ D
  intro _ _ hρ ℓ v B hB N hN hi μ hμ x y
  have hproper : B.parabolic F ≠ ⊤ := by
    intro htop
    have hs := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top B htop
    have he := hs.elim (⟨0, by omega⟩ : Fin B.length) ⟨1, by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val he)
  have he : N = (kpParabolicTriple σ D hn B).U :=
    (eq_kpRadicalSection_range σ hn B N hN hi).trans (kpParabolicTriple_U σ D hn B).symm
  have hcl : IsClosed (N : Set E) := he.symm ▸ (kpParabolicTriple σ D hn B).closed_U
  have : LocallyCompactSpace N := hcl.locallyCompactSpace
  have : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hlim : IsLimitOfCompactSubgroups N := by
    rw [he, ← kpRootShape_leviRootSubsetEquiv r B]
    exact kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn (BlockShape.leviRootSubsetEquiv r B)
  have : μ.IsMulRightInvariant :=
    Aubert.General.RepresentedParabolic.isMulRightInvariant_of_forall_isCompact_subgroup μ hlim
  have : Subsingleton (Jacquet.Coinvariants ρ N) := he.symm ▸ hqc B hproper
  have hker : N ≤ (o).ker := by
    intro g hg
    have hu : projection σ g ∈ B.unipotentSubgroup F := by rw [← hN]; exact ⟨g, hg, rfl⟩
    change (LocalFieldData.ofInstances F).ordUnits (GeneralLinear.determinant (projection σ g)) = 1
    rw [B.determinant_eq_one_of_mem_unipotentSubgroup hu, map_one]
  exact integral_kpWindowCoefficient_eq_zero o (r*n) ρ ℓ v (continuous_kpDeterminantOrder_toAdd σ D)
    hρ (hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr (SmoothRep.of ρ hρ) hqc)
    N μ hcl hker x y

variable [MeasurableSpace (Subgroup.center σ.Extension)] (m : Measure (Subgroup.center σ.Extension))
  (a : ℂ) (u : σ.Extension → ℂ)

/-- A determinant cutoff scaled to have central average `a • u` for a normalized
coefficient of the given central character. -/
def kpCoverWindow : E → ℂ :=
  (kpCentralWindowScale o m (r*n) * a) • (W).indicator u

omit [NeZero n] in
theorem kpCoverWindow_anti [TopologicalSpace E] [MeasurableSpace Q] {μ : Measure Q}
    (hu : IsKPNormalizedCoefficient μ ρ u) (z : rootsOfUnity n F) (b : ℂˣ)
    (hb : ‖(b : ℂ)‖ = 1) (hz : ∀ w, ρ (inl σ z) w = (b : ℂ) • w) (g : E) :
    kpCoverWindow σ m a u (inl σ z * g) = (↑b⁻¹ : ℂ) * kpCoverWindow σ m a u g := by
  classical
  have he : inl σ z * g ∈ W ↔ g ∈ W := by
    simp [kpDeterminantWindow, degreeWindow, kpDeterminantOrder]
  simp only [kpCoverWindow, Pi.smul_apply, smul_eq_mul, Set.indicator_apply, he,
    hu.anti _ b hb hz]
  split <;> ring

/-- The scaled cutoff is locally constant, compactly supported, supercuspidal and
has the prescribed central average. -/
theorem IsKPNormalizedCoefficient.coverWindow (hr : 0 < r) (hqc : IsKPQuasicuspidal σ D hn ρ)
    (χ : Z →* ℂˣ) (hχ : HasCentralCharacterRep ρ χ) (hunit : ∀ z, ‖(χ z : ℂ)‖ = 1) :
    letI := D.topology
    ∀ [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [m.IsHaarMeasure] [MeasurableSpace Q]
      {μ : Measure Q}, IsSmooth ρ → IsKPNormalizedCoefficient μ ρ u →
    IsLocallyConstant (kpCoverWindow σ m a u) ∧ HasCompactSupport (kpCoverWindow σ m a u) ∧
    IsCoverSupercuspForm σ (kpCoverWindow σ m a u) ∧
    centerAverage m χ (kpCoverWindow σ m a u) = a • u := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ μ hρ hu
  have hanti (z : Z) := hu.anti z.val (χ z) (hunit z) (hχ z)
  obtain ⟨d,v,ℓ,hd,hℓ,rfl⟩ := hu
  let f := kpWindowCoefficient o (r*n) ρ ℓ v
  let b := kpCentralWindowScale o m (r*n) * a
  have heq : (W).indicator (ellipticTestCoefficient ρ d v ℓ) = fun g => (d : ℂ) * star (f g) := by
    funext g
    unfold kpDeterminantWindow
    by_cases hg : g ∈ degreeWindow o (r*n) 0
    · rw [Set.indicator_of_mem hg]
      unfold f kpWindowCoefficient
      rw [Set.indicator_of_mem hg]; rfl
    · rw [Set.indicator_of_notMem hg]
      unfold f kpWindowCoefficient
      rw [Set.indicator_of_notMem hg, star_zero, mul_zero]
  have ho := continuous_kpDeterminantOrder_toAdd σ D
  have hl : IsLocallyConstant f := isLocallyConstant_kpWindowCoefficient o (r*n) ρ ℓ v ho hρ
  have hc : HasCompactSupport f := hasCompactSupport_kpWindowCoefficient o (r*n) ρ ℓ v
    (hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr (SmoothRep.of ρ hρ) hqc)
  have hw : HasCompactSupport ((W).indicator (ellipticTestCoefficient ρ d v ℓ)) := by
    rw [heq]
    exact (hc.comp_left (star_zero ℂ)).comp_left (mul_zero (d : ℂ))
  unfold kpCoverWindow
  refine ⟨?_, hw.comp_left (mul_zero b), ?_, ?_⟩
  · rw [heq]
    exact hl.comp (fun t => b * ((d : ℂ) * star t))
  · rw [heq]
    intro B hB N hN hi ν hν x y
    have hzero : ∫ s : N, f (x * s.val * y) ∂ν = 0 :=
      isCoverSupercuspForm_kpWindowCoefficient σ D hn ρ hr hqc hρ ℓ v B hB N hN hi ν hν x y
    have hconj : (∫ s : N, star (f (x * s.val * y)) ∂ν) = star (∫ s : N, f (x * s.val * y) ∂ν) :=
      integral_conj (f := fun s : N => f (x * s.val * y))
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hconj, hzero, star_zero, mul_zero]
  · have hne : ellipticTestCoefficient ρ d v ℓ 1 ≠ 0 := by
      simpa [ellipticTestCoefficient, hℓ] using hd.1.ne'
    obtain ⟨z,hz⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
    exact centerAverage_scaled_degreeWindow o m ho (Nat.mul_pos hr (NeZero.pos n)) χ hanti hne hw
      (z := z) hz a

end Langlands.KazhdanPatterson
