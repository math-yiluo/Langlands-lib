import Langlands.BaseChange.Unitary.SimilitudeOrbitRecovery
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology

/-!
# Cyclic patches for regular similitude orbital integrals

A chosen cyclic vector in each coefficient component continues to be cyclic on
an open set. This permits recovery in a neighbourhood of a regular norm.
-/

open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.Topology
open Langlands.TraceFormula Filter MeasureTheory Set Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

noncomputable section

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The locus where a specified vector is cyclic in each matrix component. -/
def cyclicVectorLocus (v : ∀ w : C.unitary.W, Fin n → C.unitary.B w) : Set C.G :=
  {γ | ∀ w, IsUnit (cyclicBasisMatrix (C.matrixComponent w γ) (v w))}

theorem exists_mem_cyclicVectorLocus {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    ∃ v, γ ∈ C.cyclicVectorLocus v := by
  choose v hv using fun w => regularCyclicBasis (C.unitary.B w) n (C.matrixComponent w γ) (hγ w)
  exact ⟨v, hv⟩

theorem isOpen_cyclicVectorLocus (v : ∀ w : C.unitary.W, Fin n → C.unitary.B w) :
    IsOpen (C.cyclicVectorLocus v) := by
  rw [cyclicVectorLocus, ofPred_forall]
  refine isOpen_iInter_of_finite fun w => ?_
  have := GeneralLocalField.t2Space (C.unitary.B w)
  have h : Continuous (fun γ => cyclicBasisMatrix (C.matrixComponent w γ) (v w)) :=
    continuous_matrix fun i j =>
      (continuous_apply i).comp (((C.continuous_matrixComponent w).pow (j : ℕ)).matrix_mulVec continuous_const)
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    isOpen_ne_fun h.matrix_det (continuous_const (y := 0))

/-- Two commuting componentwise cyclic matrices have the same commutant. -/
theorem commute_matrixUnit_iff_of_mem_cyclicVectorLocus {γ η : C.G}
    {v u : ∀ w : C.unitary.W, Fin n → C.unitary.B w}
    (hγ : γ ∈ C.cyclicVectorLocus v) (hη : η ∈ C.cyclicVectorLocus u) (h : Commute γ η)
    (x : C.H) : Commute x (C.matrixUnit γ) ↔ Commute x (C.matrixUnit η) := by
  let eval (w : C.unitary.W) := (Pi.evalMonoidHom _ w).comp (Units.coeHom C.unitary.R)
  have forward {a b : C.G} {v : ∀ w : C.unitary.W, Fin n → C.unitary.B w}
      (ha : a ∈ C.cyclicVectorLocus v) (hab : Commute b a)
      (hx : Commute x (C.matrixUnit a)) : Commute x (C.matrixUnit b) := by
    apply Commute.units_of_val
    change (x * C.matrixUnit b).val = (C.matrixUnit b * x).val
    funext w
    exact (commute_of_commute_cyclicBasisMatrix (ha w) (hx.map (eval w))
      (hab.map (C.matrixComponent w))).eq
  exact ⟨forward hγ h.symm, forward hη h⟩

theorem commute_norm_of_mem_twistedCentralizer_of_equivariant (θ : C.G →* C.G) (N : C.G → C.G)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    {δ x : C.G} (hx : x ∈ twistedCentralizer θ δ) : Commute x (N δ) := by
  have he := hNconj x δ
  rw [show twistedConj θ x δ = δ from hx] at he
  change x * N δ = N δ * x
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using congrArg (x * ·) he

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Equivariance of a regular norm makes the twisted stabilizer commutative. -/
theorem commute_of_mem_twistedCentralizer_of_regularNorm (θ : C.G →* C.G) (N : C.G → C.G)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    {δ x y : C.G} (hδ : C.IsRegularSemisimple (N δ))
    (hx : x ∈ twistedCentralizer θ δ) (hy : y ∈ twistedCentralizer θ δ) : Commute x y := by
  have h (g : C.G) (hg : g ∈ twistedCentralizer θ δ) : Commute g (N δ) :=
    C.commute_norm_of_mem_twistedCentralizer_of_equivariant θ N hNconj hg
  apply C.matrixUnit_injective
  rw [map_mul, map_mul]
  exact (Commute.units_of_val (C.unitary.commute_of_commute_regular hδ
    ((h x hx).map C.matrixUnit).units_val ((h y hy).map C.matrixUnit).units_val)).eq

/-- Multiplication by a member of the regular twisted stabilizer preserves the
stabilizer action on the representative. -/
theorem twistedCentralizer_le_mul_of_regularNorm (θ : C.G →* C.G) (N : C.G → C.G)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    {δ s : C.G} (hδ : C.IsRegularSemisimple (N δ)) (hs : s ∈ twistedCentralizer θ δ) :
    twistedCentralizer θ δ ≤ twistedCentralizer θ (s * δ) := by
  intro x hx
  change x⁻¹ * (s * δ) * θ x = s * δ
  have hc := (C.commute_of_mem_twistedCentralizer_of_regularNorm θ N hNconj hδ hx hs).inv_left
  calc
    _ = s * (x⁻¹ * δ * θ x) := by simp only [← mul_assoc, hc.eq]
    _ = s * δ := congrArg (s * ·) (show x⁻¹ * δ * θ x = δ from hx)

/-- The orbital integrals on the fixed quotient are locally constant wherever
the varying representatives have regular norm. -/
theorem eventually_integrable_eq_mul_orbit_of_regularNorm
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
    (θ : C.G →* C.G) (hθ : Continuous θ) (δ : C.G)
    (hClosed : IsClosed (range fun x : C.G => twistedConj θ x δ))
    (N : C.G → C.G) (hN : Continuous N)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    (s : B → C.G) (hs : Continuous s) (hδ : C.IsRegularSemisimple (N δ))
    (hsH : ∀ b, s b ∈ twistedCentralizer θ δ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [OpensMeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) [IsFiniteMeasureOnCompacts ν]
    (f : SchwartzBruhat C.G) (b₀ : B) (h₀ : C.IsRegularSemisimple (N (s b₀ * δ))) :
    let hH := fun b => C.twistedCentralizer_le_mul_of_regularNorm θ N hNconj hδ (hsH b)
    let a := twistedOrbitFamily θ (fun b => s b * δ) hH
    ∀ᶠ b in 𝓝 b₀, twistedCentralizer θ (s b * δ) = twistedCentralizer θ δ ∧
      Integrable (fun q => f (a (b, q))) ν ∧
      (∫ q, f (a (b, q)) ∂ν) = ∫ q, f (a (b₀, q)) ∂ν := by
  dsimp only
  let hH := fun b => C.twistedCentralizer_le_mul_of_regularNorm θ N hNconj hδ (hsH b)
  obtain ⟨v, hv⟩ := C.exists_mem_cyclicVectorLocus h₀
  let U := (fun b => N (s b * δ)) ⁻¹' C.cyclicVectorLocus v
  have hU : IsOpen U := (C.isOpen_cyclicVectorLocus v).preimage (hN.comp (hs.mul continuous_const))
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hcomm (b : B) : Commute (s b) (N (s b * δ)) :=
    C.commute_norm_of_mem_twistedCentralizer_of_equivariant θ N hNconj (hH b (hsH b))
  obtain ⟨hc, hi, hl⟩ := C.integrable_locallyConstant_mul_orbit_of_cyclic
    hasCompactOpenNeighborhoodBasis_of_mathlib θ hθ δ hClosed N hN hNconj
    (s ∘ Subtype.val) (hs.comp continuous_subtype_val) (fun b : U => hH b.val)
    (fun b : U => hcomm b.val) v (fun b : U => b.property) ν f
  obtain ⟨V, hVo, hV₀, hV⟩ := hl.exists_open (⟨b₀, hv⟩ : U)
  filter_upwards [(hU.isOpenMap_subtype_val V hVo).mem_nhds ⟨⟨b₀, hv⟩, hV₀, rfl⟩] with b hb
  obtain ⟨c, hcV, rfl⟩ := hb
  exact ⟨hc c, hi c, hV c hcV⟩

end

end Langlands.BaseChange.Unitary.SimilitudeModel
