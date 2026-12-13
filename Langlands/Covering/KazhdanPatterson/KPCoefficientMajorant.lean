import Langlands.Covering.KazhdanPatterson.KPOrbitalMajorant
import Langlands.Covering.KazhdanPatterson.KPEllipticTestCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Convolution

/-! # Determinant-shell majorants for genuine coefficients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory Filter _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap projection_sectionMap)
open HarishChandraSchwartz

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection G))
  {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G.Extension V)

local notation "E" => G.Extension
local notation "B" => GeneralLinear r F
local notation "Q" => E ⧸ Subgroup.center E

/-- The norm of a matrix coefficient, evaluated on the set-theoretic section. -/
def kpCoefficientNorm (v : V) (ℓ : Module.Dual ℂ V) (g : B) : ℂ :=
  (‖ℓ (π (sectionMap G g) v)‖ : ℂ)

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (hgen : ∀ a w, π (inl G a) w = (ε.val a : ℂ) • w)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn hgen in
/-- The norm is independent of the lift, even for a section without continuity. -/
theorem kpCoefficientNorm_projection (v : V) (ℓ : Module.Dual ℂ V) (x : E) :
    kpCoefficientNorm G π v ℓ (projection G x) = (‖ℓ (π x v)‖ : ℂ) := by
  have hε : ‖(ε.val x.left : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (fun h => hn (by rw [h, Nat.cast_zero]))
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show x.left ^ n = 1 from Subtype.ext x.left.property,
      map_one, Units.val_one]
  conv_rhs => rw [← inl_mul_sectionMap G x]
  rw [map_mul, Module.End.mul_apply, hgen, map_smul, smul_eq_mul, norm_mul, hε, one_mul]
  rfl

include hn hgen in
/-- A compact open level on the linear group for the descended norm. -/
theorem exists_kpCoefficientNorm_level :
    letI := D.topology
    ∀ (_ : IsAdmissible π) (v : V) (ℓ : SmoothDual π),
    ∃ H : HarishChandraSchwartz.CompactOpenSubgroup B,
      H.toSubgroup ≤ (determinantNorm F r).ker ∧
      IsBiInvariant H.toSubgroup (kpCoefficientNorm G π v ℓ.val) := by
  let := D.topology
  have := D.isTopologicalGroup
  intro hπ v ℓ
  obtain ⟨K₁, hK₁⟩ := hπ.1 v
  obtain ⟨K₂, hK₂⟩ := ℓ.2
  let K := K₁ ⊓ K₂
  let N := (determinantNorm F r).ker
  have ho : IsOpen (projection G '' (K : Set E) ∩ (N : Set B)) :=
    (D.isOpenMap_projection _ K.isOpen).inter (isOpen_determinantNorm_ker F r)
  obtain ⟨L, hLc, hL⟩ := LocalFieldTopology.generalLinear_compactOpen F r _
    (ho.mem_nhds (show (1 : B) ∈ _ from ⟨⟨1, K.one_mem, map_one _⟩, N.one_mem⟩))
  refine ⟨⟨L, hLc⟩, fun _ hx => (hL hx).2, ?_⟩
  intro x hx y hy g
  obtain ⟨a, ha, rfl⟩ := (hL hx).1
  obtain ⟨b, hb, rfl⟩ := (hL hy).1
  have hv : π b v = v := (Representation.mem_invariants _ v).mp hK₁ ⟨b, hb.1⟩
  have hℓ : π.dual a⁻¹ ℓ.val = ℓ.val :=
    (Representation.mem_invariants _ ℓ.val).mp hK₂ ⟨a⁻¹, K₂.inv_mem ha.2⟩
  have he : ℓ.val (π (a * sectionMap G g * b) v) = ℓ.val (π (sectionMap G g) v) := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv]
    conv_rhs => rw [← hℓ]
    simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, inv_inv]
  have he' := kpCoefficientNorm_projection G π ε hn hgen v ℓ.val (a * sectionMap G g * b)
  rw [map_mul, map_mul, projection_sectionMap, he] at he'
  exact he'

include hn hgen in
/-- Cut off to any determinant shell, the norm is Schwartz if the coefficients decay
rapidly on the inverse image of the determinant-norm kernel. -/
theorem exists_kpCoefficientNorm_schwartz :
    letI := D.topology
    haveI := D.isTopologicalGroup
    IsAdmissible π → HasRapidlyDecreasingCoefficientsOn (minorSphericalWeight F r ∘ projection G)
      (matrixHeight F r ∘ projection G) ((determinantNorm F r).ker.comap (projection G)) π →
    ∀ (v : V) (ℓ : SmoothDual π) (γ : B), ∃ h : B → ℂ, Continuous h ∧
      h ∈ schwartzSubmodule (minorSphericalWeight F r) (matrixHeight F r) ∧
      ∀ g, determinantNorm F r g = determinantNorm F r γ → h g = kpCoefficientNorm G π v ℓ.val g := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  intro hπ hdec v ℓ γ
  let N := (determinantNorm F r).ker
  have hNopen : IsOpen (N : Set B) := isOpen_determinantNorm_ker F r
  let f := kpCoefficientNorm G π v ℓ.val
  obtain ⟨H, hHN, hf⟩ := exists_kpCoefficientNorm_level G D π ε hn hgen hπ v ℓ
  have htr : ∀ g : B, IsRapidlyDecreasingOn (minorSphericalWeight F r) (matrixHeight F r) N
      (fun x => f (g * x)) := by
    intro g t
    let a := sectionMap G g
    let ℓ' : SmoothDual π :=
      ⟨π.dual a⁻¹ ℓ.val, (smoothSubrepresentation π.dual).apply_mem_toSubmodule _ ℓ.2⟩
    obtain ⟨c, hc⟩ := hdec v ℓ' t
    refine ⟨c, fun x hx => ?_⟩
    have he := kpCoefficientNorm_projection G π ε hn hgen v ℓ.val (sectionMap G g * sectionMap G x)
    rw [map_mul, projection_sectionMap, projection_sectionMap, map_mul, Module.End.mul_apply] at he
    change ‖kpCoefficientNorm G π v ℓ.val (g * x)‖ ≤ _
    rw [he, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hb := hc (sectionMap G x) hx
    simpa only [ℓ', a, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      inv_inv, Function.comp_apply, projection_sectionMap] using hb
  let φ : B ⧸ N → ℂ := fun q => if q = (γ : B ⧸ N) then 1 else 0
  have hφ : HasCompactSupport φ := by
    have := QuotientGroup.discreteTopology hNopen
    refine HasCompactSupport.intro' (K := {(γ : B ⧸ N)}) isCompact_singleton
      (isClosed_discrete _) fun q hq => ?_
    simp only [φ, Set.notMem_singleton_iff.mp hq, ite_false]
  have hmem := (translationWeights (F := F) (n := r)).mul_mem_levelSubmodule hNopen hHN hf htr hφ
  refine ⟨_, continuous_of_mem_levelSubmodule (H := H) hmem,
    levelSubmodule_le_schwartzSubmodule _ _ H hmem, ?_⟩
  intro g hg
  have hq : (g : B ⧸ N) = (γ : B ⧸ N) := by
    rw [QuotientGroup.eq]
    change determinantNorm F r (g⁻¹ * γ) = 1
    rw [map_mul, map_inv, hg, inv_mul_cancel]
  simp only [φ, hq, ite_true, mul_one]

include hn hgen in
/-- On an elliptic orbit, rapid decay implies local boundedness of the orbital
integrals of the norm and continuity of the orbital integral of the coefficient. -/
theorem hasBoundedContinuousOrbitalAverage_of_kpCoefficient [CharZero F] (hr : 0 < r)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure Q) [μ.IsHaarMeasure],
    IsAdmissible π → HasRapidlyDecreasingCoefficientsOn (minorSphericalWeight F r ∘ projection G)
      (matrixHeight F r ∘ projection G) ((determinantNorm F r).ker.comap (projection G)) π →
    ∀ (v : V) (ℓ : SmoothDual π) (γ : E), IsRegularElliptic (projection G γ) →
      HasBoundedContinuousOrbitalAverage μ (fun x => ℓ.val (π x v)) γ := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  intro μ _ hπ hdec v ℓ γ hγ
  obtain ⟨h, hc, hS, he⟩ :=
    exists_kpCoefficientNorm_schwartz G D π ε hn hgen hπ hdec v ℓ (projection G γ)
  have hf : Continuous (fun x => ℓ.val (π x v)) :=
    ((Hecke.orbitMap_locallyConstant π (hπ.1 v)).comp ℓ.val).continuous
  refine hasBoundedContinuousOrbitalAverage_of_schwartzMajorant G D hr hn hA μ _ hf γ hγ h hc hS ?_
  have hnear : ∀ᶠ x in 𝓝 γ, determinantNorm F r (projection G x) =
      determinantNorm F r (projection G γ) :=
    D.continuous_projection.continuousAt.eventually
      (((determinantNorm_isLocallyConstant F r).isOpen_fiber _).mem_nhds rfl)
  filter_upwards [hnear] with x hx q
  have hq : determinantNorm F r (projection G (centralConj x q)) =
      determinantNorm F r (projection G γ) := by
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [centralConj_mk, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hx,
        mul_comm (determinantNorm F r (projection G y)), mul_assoc, mul_inv_cancel, mul_one]
  rw [he _ hq, kpCoefficientNorm_projection G π ε hn hgen, Complex.ofReal_re]

end Langlands.KazhdanPatterson
