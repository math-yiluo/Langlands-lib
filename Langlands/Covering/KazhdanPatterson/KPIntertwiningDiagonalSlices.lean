import Langlands.Covering.MetaplecticInducedFiniteRepresentatives
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Representation.Induction.NormalizerPermutationTransport

/-! # Finite diagonal representatives for Kazhdan–Patterson sections -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝔅" => BlockShape.singletons r

private theorem kpDiagonalRationalPower_le
    (hσ' : (p).comp σ = AdelicGL.rational K r) :
    coveredLeviRationalPowerSubgroup p 𝔅 n σ hσ' ≤
      (kpRationalPowerCenterSubgroup D c σ).comap (coveredLevi p 𝔅).subtype := by
  refine sup_le ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨t, ht⟩ := exists_diagonal_of_mem_singletons_leviSubgroup K γ.property
    have hγ : (γ : RationalGL K r) = GroupScheme.GeneralLinear.diagonalMatrixUnits K t :=
      Units.ext ht
    change σ γ ∈ kpRationalPowerCenterSubgroup D c σ
    rw [hγ]
    exact Subgroup.mem_sup_left ⟨t, rfl⟩
  · intro m hm
    let m₀ := coveredLeviCoordinates p 𝔅 m
    let t : Fin r → Ideles K := BlockShape.singletonLeviUnits (Adeles K) m₀
    have ht : t ∈ torusScalarPowerSubgroup (U := Ideles K) c n r :=
      pi_mem_scalarPiSubgroup ((mem_coveredLeviPowerSubgroup_iff m).1 hm)
    have hp : GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t = p m := by
      apply Units.ext
      change Matrix.diagonal (fun i => (t i : Adeles K)) = (p m).val
      rw [← BlockShape.leviEmbedding_singletonLevi_val (Adeles K) t]
      change ((𝔅).leviEmbedding (Adeles K)
        (BlockShape.singletonLevi (Adeles K) (BlockShape.singletonLeviUnits (Adeles K) m₀))).val =
          (p m).val
      rw [BlockShape.singletonLevi_singletonLeviUnits, leviEmbedding_coveredLeviCoordinates]
    exact Subgroup.mem_sup_right ⟨t, ht, hp⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

/-- Diagonal representatives for the rational-power left subgroup and a prescribed finite
right level. The representatives have trivial archimedean projection. -/
def kpDiagonalFiniteRepresentatives (hr : 0 < r) (J : Subgroup E)
    (hJ : letI := D.adelicTopology
      ∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (p k) = 1 → k ∈ J) :
    {T : Finset (coveredLevi p 𝔅) //
      (∀ t ∈ T, AdelicGL.infinite K r (p t) = 1) ∧
      ∀ m : coveredLevi p 𝔅, ∃ t ∈ T, ∃ (h : kpRationalPowerCenterSubgroup D c σ) (k : J),
        (m : E) = h.val * t.val * k.val ∧ AdelicGL.infinite K r (p k) = 1} := by
  letI := D.adelicTopology
  classical
  let L := coveredLevi p 𝔅
  let φ : L → ℂ := fun m => if (m : E) ∈ J then 1 else 0
  have hlevel : HasFiniteLevel (coveredLeviProjection p 𝔅) φ := by
    have hc : ContinuousAt (fun m : L => (m : E)) (1 : L) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hc.eventually hJ] with k hk hkinf m
    have hkJ : (k : E) ∈ J := hk hkinf
    simp only [φ, Subgroup.coe_mul, J.mul_mem_cancel_right hkJ]
  have hσ' : (p).comp σ = AdelicGL.rational K r := MonoidHom.ext hσ
  apply Classical.indefiniteDescription
  obtain ⟨_, _, T, hT, hred⟩ :=
    exists_finiteRepresentatives_coveredLevi (B := 𝔅) (hs := hσ') hr (NeZero.pos n)
      (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
      (kpNumberFieldAdelicProjection_surjective D) hlevel
  refine ⟨T, hT, fun m => ?_⟩
  obtain ⟨t, ht, h, k, hm, hkinf, hkfix, _⟩ := hred m
  have hkJ : (k : E) ∈ J := by
    by_contra hk
    simpa [φ, hk, J.one_mem] using hkfix 1
  exact ⟨t, ht, ⟨h.val, kpDiagonalRationalPower_le D c σ hσ' h.property⟩,
    ⟨k, hkJ⟩, congrArg Subtype.val hm, hkinf⟩

/-- Each rational-power left factor acts by a scalar fixed by the inducing character and
the factor, uniformly over the section space. -/
theorem exists_scalar_kpRationalPowerCenter (hA : ∀ a : A, a ^ n = 1)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (h : kpRationalPowerCenterSubgroup D c σ) :
    ∃ a : ℂˣ, ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ e : E,
      f (h.val * e) = (a : ℂ) * f e := by
  obtain ⟨t, m, hm, hh⟩ := exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup D c σ hσ h.property
  refine ⟨ω ⟨m, hm⟩ * borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D c hm⟩,
    fun f hf e => ?_⟩
  rw [hh, mul_assoc, hf.2 t, hf.1.2.2.2.1 ⟨m, hm⟩]
  rfl

end Langlands.KazhdanPatterson
