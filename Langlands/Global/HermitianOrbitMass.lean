import Langlands.Global.HermitianConullOrbit
import Langlands.Global.HermitianNonzeroFiber
import Langlands.Global.OrbitRectangleExistence
import Langlands.Global.SimilitudeEqualDomains

/-! # Stabilizer masses for adelic frame orbits -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "H" => adelicFrameUnitary σ a
local notation "j" => frameUnitaryDiagonal σ a
open LeftCosetSpace

variable [IsSimpleRing B] (i : rationalLevels σ)
local notation "P" => unitaryFrameProjection σ a i
local notation "T" => adelicUnitaryAction σ a
local notation "v₀" => frameDiagonal (Subtype.val (frameRepresentative σ a i))

theorem unitaryFrameProjection_mul (x y : H) : P (x*y) = T y (P x) := rfl

/-- The subgroup fixing the diagonal frame at a rational level. -/
def adelicFrameStabilizer : Subgroup H where
  carrier := {g | P g = v₀}
  mul_mem' := by
    intro x y hx hy
    change P x = v₀ at hx
    change P (x*y) = v₀
    rw [unitaryFrameProjection_mul,hx]
    exact hy
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change P g = v₀ at hg
    change T g⁻¹ v₀ = v₀
    conv_lhs => rw [← hg, ← unitaryFrameProjection_mul, mul_inv_cancel]
    rfl

local notation "K" => adelicFrameStabilizer σ a i

theorem isClosed_adelicFrameStabilizer : IsClosed (K : Set H) :=
  isClosed_eq (continuous_adelicUnitaryAction σ a v₀) continuous_const

local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range j)

theorem isDiscrete_rationalFrameStabilizer : IsDiscrete (Γ : Set K) :=
  (isDiscrete_frameUnitaryDiagonal σ a).preimage (f := (K).subtype)
    continuous_subtype_val.continuousOn Subtype.val_injective

theorem unitaryFrameProjection_coset (k : K) (y : H) : P (k.val * y) = P y := by
  rw [unitaryFrameProjection_mul,show P k.val = v₀ from k.property]
  rfl

theorem unitaryFrameProjection_fiber (y z : H) (h : P y = P z) :
    ∃ k : K, y = k.val * z := by
  have hk : y * z⁻¹ ∈ K := by
    change P (y * z⁻¹) = v₀
    rw [unitaryFrameProjection_mul,h,← unitaryFrameProjection_mul,mul_inv_cancel]
    rfl
  exact ⟨⟨_,hk⟩,(inv_mul_cancel_right y z).symm⟩

/-- Finiteness of the rational covolume in the stabilizer, with no choice
of Haar normalization prescribed. -/
def HasFiniteFrameStabilizerVolume : Prop :=
  ∃ (κ : Measure K) (v : ℝ≥0∞), κ.IsHaarMeasure ∧ HasFiniteDomainMass Γ κ v

variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- Finite stabilizer covolume suffices to obtain some normalized orbit mass. -/
theorem IsNormalizedFrameFamily.exists_orbitMass
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] (hf : HasFiniteFrameStabilizerVolume σ a i) :
    ∃ m : ℝ, HasFrameOrbitRectangle σ a j μ T i (adelicFrameFiber σ a dx dw dy ν i) m := by
  let : SecondCountableTopology H := inferInstance
  let : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hK : LocallyCompactSpace K := (isClosed_adelicFrameStabilizer σ a i).locallyCompactSpace
  have hd := isDiscrete_rationalFrameStabilizer σ a i
  have hct := countable_of_isDiscrete _ hd
  obtain ⟨κ,v,hκ,hv⟩ := hf
  have := hv.rightInvariant _ hd κ
  obtain ⟨hvf,D,hD,he⟩ := hv
  have := h.finite_fiber b σ a dx dw dy ν c ha hσ hdiv i
  have hr := h.ae_adelicFrameOrbit σ a c b ha hσ hdiv i
  have hn := h.adelic_ne_zero σ a c b hσ hdiv i
  obtain ⟨κ',R,E,W,hl,hr',hs,hD',hf',hR⟩ := exists_normalized_orbitRectangle
    (K).subtype P μ κ _ (NeZero.ne _) (NeZero.ne _) hn continuous_subtype_val
    Subtype.val_injective (continuous_adelicUnitaryAction σ a v₀) hr
    (unitaryFrameProjection_coset σ a i) (unitaryFrameProjection_fiber σ a i) hD (he.trans_ne hvf)
  refine ⟨(κ' D).toReal,hr,K,inferInstance,inferInstance,inferInstance,(K).subtype,κ',D,R,E,W,measurable_subtype_coe,
    Subtype.val_injective,?_,hl,hr',hs,hct,hD',hf',rfl,hR⟩
  intro y
  rw [Subgroup.range_subtype]
  rfl

/-- Prescribing only the masses at zero and the coefficient suffices for
theta unfolding, given finite covolumes in the other stabilizers. -/
theorem IsNormalizedFrameFamily.exists_unfolding
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] {v : ℝ≥0∞}
    (hμ : HasFiniteDomainMass (j).range μ v)
    (hf : ∀ t, t ≠ 0 → t ≠ a → HasFiniteFrameStabilizerVolume σ a t)
    {m₀ m₁ : ℝ}
    (h₀ : HasFrameOrbitRectangle σ a j μ T 0 (adelicFrameFiber σ a dx dw dy ν 0) m₀)
    (h₁ : HasFrameOrbitRectangle σ a j μ T a (adelicFrameFiber σ a dx dw dy ν a) m₁) :
    ∃ m : rationalLevels σ → ℝ, m 0 = m₀ ∧ m a = m₁ ∧
      IsFrameUnfolding σ a dx dw dy ν m (μ.restrict (frameUnitaryDomain σ a))
        (realUnitaryAction σ a) (finiteUnitaryAction σ a) := by
  have hd := isDiscrete_frameUnitaryDiagonal σ a
  have := hμ.rightInvariant _ hd μ
  have : IsFiniteMeasure (μ.restrict (frameUnitaryDomain σ a)) := by
    constructor
    rw [Measure.restrict_apply_univ,frameUnitaryDomain,hμ.mass _ hd μ]
    exact lt_top_iff_ne_top.mpr hμ.1
  have ha0 : a ≠ 0 := fun he => ha.ne_zero (congrArg Subtype.val he)
  have he (t : rationalLevels σ) : ∃ n : ℝ, (t = 0 → n = m₀) ∧ (t = a → n = m₁) ∧
      HasFrameOrbitRectangle σ a j μ T t (adelicFrameFiber σ a dx dw dy ν t) n := by
    by_cases hz : t = 0
    · subst t
      exact ⟨m₀,fun _ => rfl,fun ht => (ha0 ht.symm).elim,h₀⟩
    by_cases ht : t = a
    · subst t
      exact ⟨m₁,fun h' => (hz h').elim,fun _ => rfl,h₁⟩
    obtain ⟨n,hn⟩ := h.exists_orbitMass σ a t c b ha hσ hdiv μ (hf t hz ht)
    exact ⟨n,fun h' => (hz h').elim,fun h' => (ht h').elim,hn⟩
  choose m hm using he
  exact ⟨m,(hm 0).1 rfl,(hm a).2.1 rfl,isFrameUnfolding_unitary σ a ha hdiv hσ b c
    dx dw dy ν h μ m (fun t => (hm t).2.2)⟩

end Langlands.Global.WeilSiegel
