import Langlands.Global.FiberTransport
import Langlands.Global.HermitianNormalizedFibers
import Langlands.Global.HermitianKernelOrbit

/-! # Support on rational levels from theta unfolding -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B)) (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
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
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

local notation "Γ" => frameLattice B
variable {Y G : Type*} [MeasurableSpace Y] [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)
variable (η : Measure Y)
    (U : Y → (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) ≃L[ℝ] (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B))
    (V : Y → (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B) ≃ₜ+ (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B))

/-- The nonzero rational triples, averaged under isometries, give the weighted sum
of the real and finite fiber measures. -/
def IsFrameUnfolding (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) (m : rationalLevels σ → ℝ)
    (η : Measure Y) (U : Y → X ≃L[ℝ] X) (V : Y → Xf ≃ₜ+ Xf) : Prop :=
  η ≠ 0 ∧ (∀ i, 0 ≤ m i) ∧
  (∀ γ : Γ, Measurable fun y => splitFrameAction (U y) (V y) γ) ∧
  (∀ᵐ y ∂η, (∀ x, realFrameValue σ a (U y x) = realFrameValue σ a x) ∧
    ∀ x, finiteFrameValue σ a (V y x) = finiteFrameValue σ a x) ∧
  puncturedThetaMeasure Γ η (fun y => splitFrameAction (U y) (V y)) =
    adelicFrameMeasure σ a dx dw dy ν m

omit [Module.Finite ℚ B] in
theorem finiteLevel_injective : Function.Injective (finiteLevel σ) := by
  let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial Af := (RestrictedProduct.evalRingHom (FiniteCompletion ℚ) v).domain_nontrivial
  intro x y he
  exact Subtype.ext (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ Af).injective he)

variable [IsSimpleRing B] {r : ℕ} (e : Basis (Fin r) ℚ (rationalLevels σ))
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

/-- Finite isometries preserve the support of every normalized rational fiber. -/
theorem IsNormalizedFrameFamily.mem_support (h : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (T : Xf ≃ₜ+ Xf) (hT : ∀ x, finiteFrameValue σ a (T x) = finiteFrameValue σ a x)
    (i : rationalLevels σ) {x : Xf} (hx : x ∈ (ν i).support) : T x ∈ (ν i).support := by
  obtain ⟨_, μ, ρ, ξ, _, _, _, _, _, hd, rfl⟩ := h
  have hq : Continuous (finiteLevelTuple σ a e) :=
    (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ e Af)).comp
      (continuous_finiteFrameValue σ a)
  exact hd.mem_support hq T (fun x => by rw [finiteLevelTuple, hT]; rfl)
    (y := finiteRationalTuple σ e i) hx


/-- Every nonzero rational triple belongs at the finite places to the support of
its level measure, provided the theta unfolding holds. -/
theorem IsFrameUnfolding.mem_support [IsFiniteMeasure η]
    (h : IsFrameUnfolding σ a dx dw dy ν m η U V)
    (hn : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (γ : Γ) (hγ : γ ≠ 0) (i : rationalLevels σ)
    (hi : finiteFrameValue σ a (γ : Z).2 = finiteLevel σ i) : (γ : Z).2 ∈ (ν i).support := by
  obtain ⟨hη, -, hT, hv, he⟩ := h
  let T := fun y => splitFrameAction (U y) (V y)
  let : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := hn.finite_on_compacts σ a e b
  have hp : ∀ᵐ p ∂puncturedThetaMeasure Γ η T,
      finiteFrameValue σ a p.2 = finiteLevel σ i → p.2 ∈ (ν i).support := by
    rw [he]
    apply Measure.ae_sum_iff.mpr
    intro j
    apply ae_smul_measure _ _
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hn.ae_level σ a e b j),
      Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ x ∂ν j, x ∈ (ν j).support from
        Measure.support_mem_ae)] with p hj hs
    intro hpi
    rw [← finiteLevel_injective σ (hj.symm.trans hpi)]
    exact hs
  let P := {γ : Γ // γ ≠ 0}
  have hm : Measurable (fun p : Y × P => T p.1 p.2.val) :=
    measurable_from_prod_countable_left fun δ => hT δ.val
  have hpp := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable hp)
  have : NeZero η := ⟨hη⟩
  obtain ⟨y, hy, hy'⟩ := (hv.and hpp).exists
  have hyx : V y (γ : Z).2 ∈ (ν i).support :=
    Measure.ae_count_iff.mp hy' ⟨γ,hγ⟩ ((hy.2 _).trans hi)
  have hsymm (x) : finiteFrameValue σ a ((V y).symm x) = finiteFrameValue σ a x := by
    simpa using (hy.2 ((V y).symm x)).symm
  simpa using hn.mem_support b σ a dx dw dy ν e (V y).symm hsymm i hyx

/-- The normalized unfolding and the transformation laws on a reduced test orbit
identify both distinguished stabilizer masses with the ambient mass. -/
theorem IsFrameUnfolding.masses_eq [IsFiniteMeasure η] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] (h : IsFrameUnfolding σ a dx dw dy ν m η U V)
    (hn : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hu : IsUnit (a : B)) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] (h1 : (1 : B) ∈ L)
    (w : G) (n : Dual ℚ B → G) (C : Set G) (hC : IsCompact C)
    (τ : ℝ → G) (D : ℝˣ → Dual ℝ A → G)
    (hcover : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure (frameGenerators w n),
      ∃ r : ℝ, 1 ≤ r ∧ ∃ k ∈ C, D t u = γ * (τ r * k))
    (F : SchwartzMap X ℂ → G → Z → ℂ) (horbit : IsFrameTestOrbit b σ a L w n C τ D F) :
    m a = η.real univ ∧ m 0 = η.real univ := by
  have : NeZero η := ⟨h.1⟩
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := hn.finite_on_compacts σ a e b
  have hc : 0 < η.real univ := measureReal_univ_pos
  have hf (i) : ν i (frameBox L) ≠ ⊤ := (frameBox_compact_open L).1.measure_lt_top.ne
  have hs (x : B × B × B) (hx : x ≠ 0) (i : rationalLevels σ)
      (hi : finiteFrameValue σ a (frameExtension Af x) = finiteLevel σ i) :
      frameExtension Af x ∈ (ν i).support :=
    h.mem_support b σ a dx dw dy ν m η U V e hn (frameLatticeEquiv x)
      ((map_ne_zero_iff frameLatticeEquiv frameLatticeEquiv.injective).mpr hx) i hi
  obtain ⟨-, hm, hT, hi, he⟩ := h
  refine masses_eq_of_frameKernelLimit b σ a dx dw dy L ν m hσ hu h1 (hn.ae_level σ a e b)
    ?_ ?_ (hf a) (hf 0) hm _ hc η U V hT hi he w n C hC τ D hcover F horbit hdiv e
    (hn.kernelLimit σ a e b hu hσ hdiv hc.le)
  · have hx : frameExtension Af ((1,0,0) : B × B × B) = (1,0,0) := by
      simp [frameExtension, ← Algebra.TensorProduct.one_def]
    rw [← hx]
    exact hs _ (by simp) _ (hx ▸ finiteFrameValue_first σ a)
  · have hx : frameExtension Af ((0,1,0) : B × B × B) = (0,1,0) := by
      simp [frameExtension, ← Algebra.TensorProduct.one_def]
    rw [← hx]
    exact hs _ (by simp) _ (hx ▸ finiteFrameValue_second σ a)

end Langlands.Global.WeilSiegel
