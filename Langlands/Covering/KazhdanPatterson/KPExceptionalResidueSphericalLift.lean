import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Representation.Induction.CompactLocallyConstant

/-! # Spherical lifts through the compact-finite exceptional residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold ENat NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction
open private exists_kpFiniteCompactRepresentatives from
  Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices

private theorem exists_invariant_lift_of_finite_orbit {G : Type*} [Group G]
    (F : Submodule ℂ (G → ℂ)) (θ : (G → ℂ) → G → ℂ)
    (ha : ∀ f ∈ F, ∀ g ∈ F, θ (f + g) = θ f + θ g)
    (hs : ∀ a : ℂ, ∀ f ∈ F, θ (a • f) = a • θ f)
    (L : Subgroup G)
    (hfin : ∀ f ∈ F, (Set.range fun k : L => Whittaker.rightTranslation ℂ G k.val f).Finite)
    (he : ∀ f ∈ F, ∀ k : L, Whittaker.rightTranslation ℂ G k.val f ∈ F ∧
      θ (Whittaker.rightTranslation ℂ G k.val f) = Whittaker.rightTranslation ℂ G k.val (θ f))
    {φ : G → ℂ} (hφ : φ ∈ Submodule.span ℂ (θ '' (F : Set _)))
    (hfix : ∀ k ∈ L, ∀ x, φ (x * k) = φ x) :
    ∃ f ∈ F, θ f = φ ∧ ∀ k ∈ L, ∀ x, f (x * k) = f x := by
  classical
  let T : F →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f => θ f.val
      map_add' := fun f g => ha _ f.property _ g.property
      map_smul' := fun a f => hs a _ f.property }
  have hle : Submodule.span ℂ (θ '' (F : Set _)) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  obtain ⟨f, rfl⟩ := hle hφ
  let R := Whittaker.rightTranslation ℂ G
  let s := (hfin f.val f.property).toFinset
  have hmem (g : G → ℂ) : g ∈ s ↔ ∃ k : L, R k.val f.val = g :=
    Set.Finite.mem_toFinset _
  have hne : (s.card : ℂ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨_, (hmem _).mpr ⟨1, rfl⟩⟩
  have hsum : ∃ y : F, y.val = ∑ g ∈ s, g ∧ T y = (s.card : ℂ) • T f := by
    have H (g) (hg : g ∈ s) : ∃ a : F, a.val = g ∧ T a = T f := by
      obtain ⟨k, rfl⟩ := (hmem g).mp hg
      obtain ⟨hk, htk⟩ := he f.val f.property k
      exact ⟨⟨_, hk⟩, rfl, htk.trans (funext (hfix k.val k.property))⟩
    choose a ha hta using H
    refine ⟨∑ i : s, a i i.property, ?_, ?_⟩
    · change F.subtype _ = _
      rw [map_sum]
      simp only [Submodule.subtype_apply, ha]
      exact Finset.sum_attach s id
    · simp [map_sum, hta, Nat.cast_smul_eq_nsmul]
  obtain ⟨y, hy, hty⟩ := hsum
  refine ⟨(s.card : ℂ)⁻¹ • y.val, F.smul_mem _ y.property, ?_, ?_⟩
  · rw [hs _ _ y.property, show θ y.val = _ from hty, inv_smul_smul₀ hne]
  intro k hk x
  have hperm (a : L) (g) (hg : g ∈ s) : R a.val g ∈ s := by
    obtain ⟨b, rfl⟩ := (hmem g).mp hg
    exact (hmem _).mpr ⟨a * b, by rw [Subgroup.coe_mul, map_mul]; rfl⟩
  have heq : R k (∑ g ∈ s, g) = ∑ g ∈ s, g := by
    rw [map_sum]
    refine Finset.sum_nbij' (R k) (R k⁻¹) (hperm ⟨k,hk⟩) (hperm ⟨_, L.inv_mem hk⟩)
      (fun g _ => ?_) (fun g _ => ?_) (fun g _ => rfl)
    · change (R k⁻¹ * R k) g = g
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · change (R k * R k⁻¹) g = g
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hy, Pi.smul_apply, Pi.smul_apply]
  exact congrArg (fun z : ℂ => (s.card : ℂ)⁻¹ • z) (congrFun heq x)

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

variable [Finite A]

include hOpen hπ in
/-- The orbit under the lifted level is finite, with no closedness condition on the lift. -/
theorem finite_rightTranslation_liftedLevelAway (X : Set (KTheory.NumberFieldPlace K))
    {f : E → ℂ} (hf : letI := D.adelicTopology; HasFiniteLevel p f) :
    (Set.range fun k : D.liftedLevelAway X => Whittaker.rightTranslation ℂ E k.val f).Finite := by
  let := D.adelicTopology
  obtain ⟨B, -, hB⟩ := exists_kpFiniteCompactRepresentatives D hOpen hπ
    (Langlands.Induction.rightFunctionStabilizer f) hf
  apply (B.finite_toSet.image (fun g => Whittaker.rightTranslation ℂ E g f)).subset
  rintro _ ⟨k, rfl⟩
  obtain ⟨y, hy, -, he⟩ := D.mem_liftedLevelAway_iff.mp k.property
  obtain ⟨b, hb, a, hba⟩ := hB (D.coverMap y) (D.infinite_kpNumberFieldAdelicProjection_coverMap hy)
    ((mem_standardCompact_iff K r _).mp
      (kpNumberFieldAdelicProjection_coverMap_mem_standardCompact D y hy)).2
  refine ⟨b, hb, ?_⟩
  funext x
  change f (x * b) = f (x * k.val)
  rw [← he, hba, ← mul_assoc]
  exact (a.property _).symm

/-- Lifting at every complementary level, for a given section space and residue. -/
def KPSphericalResidueLifting (F : Submodule ℂ (E → ℂ)) (θ : (E → ℂ) → E → ℂ) : Prop :=
  ∀ (X : Set (KTheory.NumberFieldPlace K)) (φ : E → ℂ),
    φ ∈ Submodule.span ℂ (θ '' (F : Set _)) →
    (∀ k ∈ D.liftedLevelAway X, ∀ x, φ (x * k) = φ x) →
    ∃ f ∈ F, θ f = φ ∧ ∀ k ∈ D.liftedLevelAway X, ∀ x, f (x * k) = f x

/-- A spherical vector in the span of compact-finite residues comes from a single
compact-finite section fixed by the same lifted level. -/
theorem IsKPExceptionalResidue.exists_spherical_lift_kFinite
    {ε : A →* ℂˣ} {l : Fin r → ℝ} {Λ : Fin r → Fin r → ℂ → ℂ}
    {Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)} {θ : (E → ℂ) → E → ℂ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F : (Fin r → ℂ) → E → ℂ,
        IsFlatBorelFamily p f F → Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    : KPSphericalResidueLifting D S θ := by
  intro X φ hφ hfix
  obtain ⟨ha, hs⟩ := hθ.map_add_smul_kFinite D c hOpen hπ hA σ hσ ω hω hl hchamber hmero hΛ
  have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmero 0 (Submodule.zero_mem _) 1).2.1
  refine exists_invariant_lift_of_finite_orbit S θ ha hs _
    (fun f hf => finite_rightTranslation_liftedLevelAway D hOpen hπ X hf.1.1.2.2.1) ?_ hφ hfix
  intro f hf k
  have hk : AdelicGL.infinite K r (p k.val) = 1 := by
    obtain ⟨y, hy, -, he⟩ := D.mem_liftedLevelAway_iff.mp k.property
    rw [← he]
    exact D.infinite_kpNumberFieldAdelicProjection_coverMap hy
  exact ⟨rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D c hOpen hπ hA σ hσ ω hf hk,
    kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one D c hOpen hπ hA σ hσ ω
      hω hl hchamber hmero hne hθ hf hk⟩

end Langlands.KazhdanPatterson
