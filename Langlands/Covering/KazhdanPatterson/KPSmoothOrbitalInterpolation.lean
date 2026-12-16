import Langlands.Covering.KazhdanPatterson.KPSmoothPowerOrbit
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Prescribing finitely supported orbital integrals by smooth anti-genuine tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology Global TraceFormula QuotientIntegration
open Covering.CentralCover
open scoped CompactlySupported Classical

variable {ι : Type*}
namespace KPGenuineOrbitFamily
variable {A H E : Type*} [CommGroup A] [Group H] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [MeasurableSpace E] [BorelSpace E]
  {p : E →* H} {κ : A →* E} {γ : ι → E} (D : KPGenuineOrbitFamily p κ γ)
local notation "Q" x => LeftQuotient (twistedCentralizer (MonoidHom.id _) x)
local notation:max "O" x:max => twistedOrbitFunction (MonoidHom.id _) x id
variable [∀ i, MeasurableSpace (Q (γ i))] [∀ i, BorelSpace (Q (γ i))]
  {ν : ∀ i, Measure (Q (γ i))}

/-- Orbital integrals of one compact test as a finitely supported function. -/
def orbitalValues (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i)))) :
    C_c(E, ℂ) →ₗ[ℂ] (ι →₀ ℂ) := by
  let F (f : C_c(E, ℂ)) (i : ι) := ∫ q, f (O (γ i) q) ∂ν i
  have hs (f : C_c(E, ℂ)) : (Function.support (F f)).Finite := by
    refine (D.finite _ f.hasCompactSupport).subset fun i hfi => ?_
    by_contra h
    have hz (q : Q (γ i)) : f (O (γ i) q) = 0 := by
      induction q using Quotient.inductionOn with | h x =>
      by_contra hx
      refine h ⟨_, subset_tsupport f hx, p.map_isConj (isConj_iff.mpr ⟨x⁻¹, ?_⟩)⟩
      rw [inv_inv]
      rfl
    exact hfi (by simp [F, hz])
  refine { toFun := fun f => Finsupp.ofSupportFinite (F f) (hs f), map_add' := ?_, map_smul' := ?_ }
  · intro f g
    ext1 i
    have hc : Continuous (O (γ i)) := by
      apply continuous_quot_lift
      exact (continuous_inv.mul continuous_const).mul continuous_id
    have hi (k : C_c(E, ℂ)) : Integrable (fun q => k (O (γ i) q)) (ν i) :=
      (integrable_map_measure k.continuous.aestronglyMeasurable hc.measurable.aemeasurable).mp
        (k.integrable (μ := (ν i).map (O (γ i))))
    exact integral_add (hi f) (hi g)
  · intro z f
    ext1 i
    exact integral_const_mul z (fun q => f (O (γ i) q))

theorem orbitalValues_apply (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i))))
    (f : C_c(E, ℂ)) (i : ι) : D.orbitalValues hf f i = orbitalIntegral (γ i) (ν i) f := by
  have he : twistedOrbitFunction (MonoidHom.id E) (γ i) f = f ∘ O (γ i) := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl
  simp only [orbitalIntegral, twistedOrbitalIntegral, he]
  rfl

private theorem dual_apply (L : (ι →₀ ℂ) →ₗ[ℂ] ℂ) (w : ι →₀ ℂ) :
    L w = ∑' i, L (Finsupp.single i 1) * w i := by
  rw [tsum_eq_sum (s := w.support) (by
    intro i hi
    rw [Finsupp.notMem_support_iff.mp hi, mul_zero])]
  calc
    L w = L (∑ i ∈ w.support, Finsupp.single i (w i)) := congrArg L (Finsupp.sum_single w).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Finsupp.single i (w i) = w i • Finsupp.single i (1 : ℂ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

include D in
/-- Absence of any annihilating coefficient family gives exact interpolation,
including zero at every index outside the requested finite support. -/
theorem interpolate (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i))))
    (T : Submodule ℂ C_c(E, ℂ)) (hz : ∀ c : ι → ℂ,
      (∀ f ∈ T, ∑' i, c i * orbitalIntegral (γ i) (ν i) f = 0) → ∀ i, c i = 0)
    (w : ι →₀ ℂ) : ∃ f ∈ T, ∀ i, orbitalIntegral (γ i) (ν i) f = w i := by
  suffices w ∈ T.map (D.orbitalValues hf) by
    obtain ⟨f, hf', rfl⟩ := this
    exact ⟨f, hf', fun i => (D.orbitalValues_apply hf f i).symm⟩
  by_contra hw
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hw
  have he := hz (fun i => L (Finsupp.single i 1)) (by
    intro f ht
    have hh : L (D.orbitalValues hf f) = 0 := hker ⟨f, ht, rfl⟩
    simpa only [dual_apply L (D.orbitalValues hf f), orbitalValues_apply] using hh)
  exact hL (by rw [dual_apply]; simp [he])

end KPGenuineOrbitFamily

namespace KPTraceCoverData
open BaseChange
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "Y" => fun x : B.Levi K => C.rationalLift (B.leviEmbedding K (x ^ n))

/-- Smooth anti-genuine interpolation on the good rational power classes of a single block. -/
theorem interpolate_powerOrbitalIntegrals (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (x : ι → B.Levi K)
    (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) (x i))))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) (x i)) id))) →
      ∀ w : ι →₀ ℂ, ∃ f : E → ℂ, kpTraceAntiGenuine κ C.ε f ∧ IsCoverTestFunction π f ∧
        ∀ i, orbitalIntegral ((Y) (x i)) (ν i) f = w i := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro ν hn hf w
  have hs := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  let T : Submodule ℂ C_c(E, ℂ) :=
    { carrier := {f | kpTraceAntiGenuine κ C.ε f ∧ ⇑f ∈ smoothCoverAlgebra π}
      zero_mem' := ⟨fun _ _ => (mul_zero _).symm, (smoothCoverAlgebra π).zero_mem⟩
      add_mem' := by
        intro f g h k
        refine ⟨fun a z => ?_, (smoothCoverAlgebra π).add_mem h.2 k.2⟩
        rw [CompactlySupportedContinuousMap.add_apply, CompactlySupportedContinuousMap.add_apply,
          h.1 a z, k.1 a z, mul_add]
      smul_mem' := by
        intro u f h
        refine ⟨fun a z => ?_, (smoothCoverAlgebra π).smul_mem h.2 u⟩
        rw [CompactlySupportedContinuousMap.smul_apply, CompactlySupportedContinuousMap.smul_apply,
          h.1 a z, mul_smul_comm] }
  have hz (d : ι → ℂ) (hd : ∀ f ∈ T, ∑' i, d i * orbitalIntegral ((Y) (x i)) (ν i) f = 0) :
      ∀ i, d i = 0 := by
    refine PowerOrbitVanishing.eq_zero B C hr h1 hB hx
      (C.powerOrbitVanishing_of_smooth B hr h1 hB x hx d ν hn hf ?_)
    intro f ha hs
    exact hd ⟨⟨f, hs.1.1⟩, hs.2.1⟩ ⟨ha, hs.1⟩
  obtain ⟨f, hf', he⟩ := (C.powerOrbitFamily B hr h1 hB x hx).interpolate hf T hz w
  exact ⟨f, hf'.1, kpTrace_test_of_smooth hf'.2 f.hasCompactSupport, he⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
