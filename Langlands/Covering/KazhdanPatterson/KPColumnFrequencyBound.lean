import Langlands.Covering.KazhdanPatterson.KPColumnSquareIntegral
import Langlands.Covering.KazhdanPatterson.KPColumnFourierBound
import Langlands.AllField.Group.GL.CompactOpen

/-! # A common frequency for separated mirabolic samples -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic
open scoped _root_.Topology Matrix ENNReal NNReal

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- The additive character associated to a row. -/
def frequencyCharacter (ψ : UnitaryAdditiveCharacter F) (y : Fin (m+1) → F) :
    AddChar (Fin (m+1) → F) ℂ :=
  ψ.complex.compAddMonoidHom (AddMonoidHom.mk' (fun c => y ⬝ᵥ c) (dotProduct_add y))

/-- The kernel of the projection acts by unitary scalars. -/
def HasUnitaryKernel (C : Cover F m E) (ρ : Representation ℂ E V) : Prop :=
  ∀ z, C.proj z = 1 → ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v, ρ z v = a • v

variable (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
  (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F)

omit [IsTopologicalGroup E] in
private theorem columnIntegral_norm_eq_of_linearPart (hk : HasUnitaryKernel C ρ)
    (g h : E) (hgh : C.linearPart g = C.linearPart h) (y : Fin (m+1) → F) (v : V) :
    ‖columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (frequencyCharacter ψ y) (ρ g v)‖ₑ =
      ‖columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (frequencyCharacter ψ y) (ρ h v)‖ₑ := by
  have := GeneralLocalField.secondCountableTopology F
  let d := lastColumn (C.proj (g * h⁻¹))
  have he : C.proj (g * h⁻¹) = C.proj (C.shift d) := by
    have hp : projection (C.proj (g * h⁻¹)) = 1 := by
      change C.linearPart (g * h⁻¹) = 1
      rw [map_mul, map_inv, hgh, mul_inv_cancel]
    exact (eq_radicalElement_mul_levi _).trans (by rw [hp, map_one, mul_one,
      Cover.shift, C.proj_column])
  let z := (C.shift d)⁻¹ * (g * h⁻¹)
  obtain ⟨a,ha,hz⟩ := hk z (by unfold z; rw [map_mul, map_inv, he, inv_mul_cancel])
  have hv : ρ g v = a • ρ (C.shift d) (ρ h v) := by
    have hg : g = C.shift d * (z * h) := by simp [z, mul_assoc]
    rw [hg, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hz, map_smul]
  let χ := frequencyCharacter ψ y
  let μ := rowMeasure ν (m+1)
  have hs (w : V) : columnIntegral C ρ ℓ μ χ (a • w) = a * columnIntegral C ρ ℓ μ χ w := by
    unfold columnIntegral
    simp_rw [map_smul, smul_eq_mul, mul_left_comm (χ _) a]
    exact integral_const_mul _ _
  have hχ : ‖χ d‖ = 1 := ψ.norm_complex _
  rw [hv, hs, columnIntegral_shift, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
    ha, hχ, one_mul, one_mul]

/-- For a column difference one can choose a frequency in any prescribed
neighborhood where the square sums are bounded over all separated families. -/
def KPColumnFrequencyBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
    (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    HasUnitaryKernel C ρ → HasSquareBound C ρ ℓ →
    ∀ (d : Fin (m+1) → F) (v : V) (N : Set (GeneralLinear (m+1) F)), N ∈ 𝓝 1 →
    ∀ (t : ℝ≥0) (y₀ : Fin (m+1) → F) (U : Set (Fin (m+1) → F)), U ∈ 𝓝 y₀ →
    ∃ y ∈ U, ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (ι : Type) [Fintype ι] (g : ι → E),
      (∀ i, C.size (g i) = t) →
      (∀ i j, (C.linearPart (g i))⁻¹ * C.linearPart (g j) ∈ N → i = j) →
      ∑ i, ‖columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (frequencyCharacter ψ y)
        (ρ (g i) (ρ (C.shift d) v - v))‖ₑ ^ 2 ≤ B

set_option maxHeartbeats 1200000 in
theorem kpColumnFrequencyBound : KPColumnFrequencyBoundStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ ν ψ hρ hℓ hk hs d v N hN t y₀ U hU
  classical
  have := GeneralLocalField.secondCountableTopology F
  have := valuativeGeneralLinearNonarchimedean F (m+1)
  let μ := rowMeasure ν (m+1)
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let w := ρ (C.shift d) v - v
  obtain ⟨K,hK⟩ := hρ w
  have hL : levi ⁻¹' (C.proj '' (K : Set E)) ∈ 𝓝 1 :=
    ((C.isOpenMap_proj _ K.isOpen).preimage continuous_levi).mem_nhds
      ⟨1,K.one_mem,by rw [map_one, map_one]⟩
  obtain ⟨H,hH⟩ := NonarchimedeanGroup.is_nonarchimedean _ (inter_mem hN hL)
  let Q := (GeneralLinear (m+1) F) ⧸ H.toSubgroup
  let q : E → Q := fun g => ↑(C.linearPart g)
  let I := {i : Q // ∃ g, C.size g = t ∧ q g = i}
  choose a ha hq using fun i : I => i.property
  have hsep (i j : I) (hij : (C.linearPart (a i))⁻¹ * C.linearPart (a j) ∈ H) : i = j := by
    apply Subtype.ext
    rw [← hq, ← hq]
    exact QuotientGroup.eq.mpr hij
  let f (i : I) := fun c => ℓ (ρ (C.shift c) (ρ (a i) w))
  have hf (i : I) : f i ∈ schwartzBruhatSubmodule (Fin (m+1) → F) :=
    kpColumnDifferenceSupport F m E V C ρ ℓ hρ hℓ (a i) d v
  obtain ⟨B,hB,hb⟩ := kpColumnSquareIntegral F m E V C ρ ℓ ν hρ hs w H
    (H.isOpen.mem_nhds H.one_mem) t
  have hsum (s : Finset I) : ∑ i ∈ s, (∫⁻ c, ‖f i c‖ₑ ^ 2 ∂μ) ≤ B := by
    rw [← Finset.sum_attach]
    exact hb s (fun i => a i.val) (fun i => ha i.val)
      (fun i j h => Subtype.ext (hsep i.val j.val h))
  have hu : (fun y => -y) ⁻¹' U ∈ 𝓝 (-y₀) := (continuous_neg.tendsto _) (by rwa [neg_neg])
  obtain ⟨S,hS,hsub,hc⟩ := local_compact_nhds hu
  have hp : μ S ≠ 0 := (lt_of_lt_of_le (isOpen_interior.measure_pos μ
    ⟨_,mem_interior_iff_mem_nhds.mpr hS⟩) (measure_mono interior_subset)).ne'
  obtain ⟨b,hb',D,hD,hd⟩ := kpColumnFourierBound F ψ (m+1) μ S hc hp I f hf ⟨B,hB,hsum⟩
  refine ⟨-b,hsub hb',D,hD,fun ι _ g hg hgsep => ?_⟩
  let e : ι → I := fun i => ⟨q (g i),g i,hg i,rfl⟩
  have hinj : Function.Injective e := by
    intro i j he
    exact hgsep i j (hH (QuotientGroup.eq.mp (congrArg Subtype.val he))).1
  have h := hd (Finset.univ.image e)
  rw [Finset.sum_image hinj.injOn] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  have hmem : (C.linearPart (g i))⁻¹ * C.linearPart (a (e i)) ∈ H :=
    QuotientGroup.eq.mp (hq (e i)).symm
  obtain ⟨k,hk₁,hk₂⟩ := (hH hmem).2
  have he : C.linearPart (g i * k) = C.linearPart (a (e i)) := by
    rw [map_mul, show C.linearPart k = _ from (congrArg projection hk₂).trans (projection_levi _),
      mul_inv_cancel_left]
  have heq := columnIntegral_norm_eq_of_linearPart C ρ ℓ ν ψ hk _ _ he (-b) w
  rw [map_mul, Module.End.mul_apply, show ρ k w = w from hK ⟨_,hk₁⟩] at heq
  rw [heq]
  have hχ (c : Fin (m+1) → F) : frequencyCharacter ψ (-b) (-c) = ψ.complex (b ⬝ᵥ c) := by
    change ψ.complex (-b ⬝ᵥ -c) = _
    rw [neg_dotProduct, dotProduct_neg, neg_neg]
  unfold columnIntegral
  simp_rw [hχ]
  rfl

end Langlands.KazhdanPatterson.MirabolicRank
