import Langlands.Endoscopy.Generic.TwistedHowe
import Langlands.Endoscopy.Generic.TwistedIsolationProof
import Langlands.Endoscopy.Tempered.HoweGermProof
import Langlands.Endoscopy.Tempered.GermDilationProof

/-! # Independence of the tensor factor in the twisted expansion -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter Tempered Tempered.HoweGerm
open scoped _root_.Topology

universe g h o k

theorem twistedHowe : TwistedHoweStatement.{g,h,o,k} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _
    μ _ _ ν _ _ θ ι V P v Θ O _ D e b χ t U T L hθ hι hfix hV hcV hp hv hker he hU ht hD hg
  let := t2Space_of_finiteDimensional F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  obtain ⟨hc, hi, hN, hr, hl⟩ := hD
  have ht2 : Tendsto (fun n => (↑(t n ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  obtain ⟨Q, K, hk, hQ, ⟨W, hw, hw'⟩, A, hA, h⟩ := hg
  let R (n : ℕ) := dilateDistribution (t n ^ 2) Q
  have hinv (n : ℕ) (g : H) : pushforward (Homeomorph.smul g) (R n) = R n :=
    (dilate_support hQ (t n ^ 2) (K' := Set.univ) (fun _ _ => Set.mem_univ _)).1 g
  obtain ⟨n, a, c, hcoeff⟩ := uniform D hN R hinv (offFiber hk hQ χ hc hi ht2)
    (latticeInvariantTests L) W hw'
  let s := t n ^ 2
  have hu : (fun x : Y => s⁻¹ • x) ⁻¹' U ∈ 𝓝 (0 : Y) := by
    apply (continuous_const_smul s⁻¹).continuousAt.preimage_mem_nhds
    simpa only [smul_zero] using hU
  refine ⟨fun _ r => a r * dilationRadius (t n) ^ D.dim,
    fun _ j => c j * dilationRadius (t n) ^ D.lowerDim j, ?_⟩
  intro u hmass
  refine ⟨_, inter_mem (e.open_source.mem_nhds he) (inter_mem hA hu), ?_⟩
  intro φ hφ
  obtain ⟨f, hf⟩ := GermDilation.transport e φ (fun _ hx => (hφ hx).1)
  have hid : P v f = Hecke.TestFunction.pullback (twistedTranslation θ 1) (P v f) := by
    ext x
    change P v f x = P v f (1 * x * (θ 1)⁻¹)
    simp
  have hdiff := hker (twistedPush μ ν θ ι V P hθ hι hfix hV hcV hp u v f f 1 (P v f) 1
    hmass (by rw [one_mul, hv]) hid (fun _ _ => rfl))
  rw [one_smul, LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
  rw [tensorLift, chartTransport_eq hf, hdiff, h φ f (fun _ hx => (hφ hx).2.1) hf]
  have h' := hcoeff _ (onLattice ψ hs hn dY s U φ (fun _ hx => (hφ hx).2.2))
  have hcancel : R n (scalarDilation s (T φ)) = Q (T φ) := by
    change Q (scalarDilation s⁻¹ (scalarDilation s (T φ))) = Q (T φ)
    congr 1
    ext x
    rw [scalarDilation_apply, scalarDilation_apply, inv_inv, inv_smul_smul]
  rw [← hcancel, h']
  unfold SquareHomogeneous at hr hl
  simp only [CharacterGerm.withCoefficients, s, T, hr, hl, mul_assoc]
  rfl

end Langlands.Endoscopy.Generic
