import Langlands.Endoscopy.Generic.TwistedLocalHowe
import Langlands.Endoscopy.Generic.TwistedIsolationProof
import Langlands.Endoscopy.Tempered.LocalHoweProof
import Langlands.Endoscopy.Tempered.GermDilationProof

/-! # Fourier extension and local bounds for the normalized descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter Tempered
open scoped _root_.Topology

universe g h o k

theorem twistedLocalHowe : TwistedLocalHoweStatement.{g,h,o,k} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _
    μ _ _ ν _ _ θ ι V P v Θ O _ D e N t T hθ hι hfix hV hcV hp hv hker he ht hconj hβ hmp
    hN hr hl hbounds
  let := t2Space_of_finiteDimensional F Y
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := secondCountableTopology_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  have hdesc (u : SchwartzBruhat G) (hu : ofMeasure μ u = 1) (b b' : SchwartzBruhat H)
      (hb : ∀ E : Distribution H, E.IsConjugationInvariant → E b' = E b) :
      Θ (P u b) = Θ (P v b') := by
    have hid : P v b' = Hecke.TestFunction.pullback (twistedTranslation θ 1) (P v b') := by
      ext x
      change P v b' x = P v b' (1 * x * (θ 1)⁻¹)
      simp
    have hdiff := hker (twistedPush μ ν θ ι V P hθ hι hfix hV hcV hp u v b b' 1 (P v b') 1
      hu (by rw [one_mul, hv]) hid hb)
    rwa [one_smul, LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
  have hinv : Distribution.IsConjugationInvariant (Θ.comp (P v)) := by
    apply (Distribution.isConjugationInvariant_iff _).mpr
    intro g b
    exact (hdesc v hv b _ (fun E hE => (Distribution.isConjugationInvariant_iff E).mp hE g b)).symm
  obtain ⟨Q,hQ,hR⟩ := chartFourier ψ hs hn dY e (Θ.comp (P v)) he hinv hconj hβ hmp
  have ht2 : Tendsto (fun n => (↑(t n ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  let R (n : ℕ) := dilateDistribution (t n ^ 2) Q
  obtain ⟨hi,hu⟩ := hR (fun n => t n ^ 2) ht2
  obtain ⟨L,ho,hc,n,a,c,hcoeff⟩ := LocalHowe.coefficients D hN R hi (hbounds Q hQ hu)
  let B := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let U := (B.annihilator (L : Set Y) : Set Y)
  have hU : U ∈ 𝓝 (0 : Y) := (B.isOpen_annihilator hc).mem_nhds (AddSubgroup.zero_mem _)
  have hL : B.annihilator U = L := compactOpenDoubleAnnihilator B L dY.measure ho hc
  let s := t n ^ 2
  have hsU : (fun x : Y => s⁻¹ • x) ⁻¹' U ∈ 𝓝 (0 : Y) := by
    apply (continuous_const_smul s⁻¹).continuousAt.preimage_mem_nhds
    simpa only [smul_zero] using hU
  refine ⟨fun _ r => a r * dilationRadius (t n) ^ D.dim,
    fun _ j => c j * dilationRadius (t n) ^ D.lowerDim j, ?_⟩
  intro u hmass
  refine ⟨_, inter_mem (e.open_source.mem_nhds he) hsU, ?_⟩
  intro φ hφ
  obtain ⟨f,hf⟩ := GermDilation.transport e φ (fun _ hx => (hφ hx).1)
  have htest : scalarDilation s (T φ) ∈ latticeInvariantTests L := by
    rw [← hL]
    exact HoweGerm.onLattice ψ hs hn dY s U φ (fun _ hx => (hφ hx).2)
  have hcancel : R n (scalarDilation s (T φ)) = Q (T φ) := by
    change Q (scalarDilation s⁻¹ (scalarDilation s (T φ))) = Q (T φ)
    congr 1
    ext x
    rw [scalarDilation_apply, scalarDilation_apply, inv_inv, inv_smul_smul]
  have hval : Θ (P v f) = Q (T φ) := hQ φ f hf
  rw [tensorLift, chartTransport_eq hf, hdesc u hmass f f (fun _ _ => rfl),
    hval, ← hcancel, hcoeff _ htest]
  unfold SquareHomogeneous at hr hl
  simp only [CharacterGerm.withCoefficients, s, T, hr, hl, mul_assoc]
  rfl

end Langlands.Endoscopy.Generic
