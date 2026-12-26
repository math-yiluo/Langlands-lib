import Langlands.Endoscopy.Tempered.EvenPowerSlicesStatement
import Langlands.Endoscopy.Tempered.EvenPowerFrameProof
import Langlands.Endoscopy.Tempered.HomogeneousRayProof
import Langlands.Endoscopy.Tempered.AdjointSlicesProof

/-! # Applying the even orthogonal frame on a square ray -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix Generic Tempered MeasureTheory HarmonicAnalysis NormedSpace Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField F]
  [IsUltrametricDist F]

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))
end

attribute [local instance] supRing supAlgebra supComplete
set_option maxHeartbeats 2000000 in
theorem evenPowerSlices : EvenPowerSlicesStatement := by
  intro F _ _ _ _ _ _ m d Y G J χ
  let _ := evenAdjoint m d
  obtain ⟨hlc, hsc, hY, hcont, hcomm, _⟩ := evenAction F m d
  obtain ⟨hχ, hinv, hscale, hsum, C, hC, heq, hdeg, _, hd⟩ := evenPowerFrame F m d
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨q,hq,hv,_⟩ := hd x
    exact ⟨q,hq,hv⟩
  · intro x hn ht
    obtain ⟨_,_,_,h⟩ := hd x
    obtain ⟨hi,he,_⟩ := h hn ht
    exact ⟨hi, he.self_of_nhds⟩
  intro _ _ μ _ _ _ db _ e s I O A D N Δ c a b X x he he0 hexp hnil hD hN hA hs hdim hcount
    hX hcov hm hr hw
  have hfix (r : O) : ∃ g : G, (s ^ 2) • (g • x r) = x r := by
    obtain ⟨g, _, hg, _⟩ := (evenOrbit F m d (x r)).2 (hnil r).1 s⁻¹
    refine ⟨g, ?_⟩
    rw [hg, inv_pow, smul_inv_smul]
  let : Nonempty (Fin A.count) := ⟨⟨0,hcount⟩⟩
  obtain ⟨hz, B, L, ht, hB, hfull, hL, hsmall, hdet⟩ :=
    homogeneousRay X s χ b C (evenDegree m) hs hχ hinv hscale hX hcov heq hdeg
  let ρ : G →* Matrix (Index m) (Index m) F := (Units.coeHom _).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hi : Topology.IsEmbedding (lieSpace m d).subtypeL := Topology.IsEmbedding.subtypeVal
  let _ : TotallyDisconnectedSpace (Matrix (Index m) (Index m) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Index m → Index m → F))
  have hρc : Continuous ρ := Units.continuous_val.comp continuous_subtype_val
  let _ : TotallyDisconnectedSpace G :=
    ⟨isTotallyDisconnected_of_image hρc.continuousOn hρ
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have topology (Z : Type) [NormedAddCommGroup Z] [NormedSpace F Z]
      [FiniteDimensional F Z] (i : Z →L[F] Matrix (Index m) (Index m) F)
      (hi : Topology.IsEmbedding i) :
      CompleteSpace Z ∧ LocallyCompactSpace Z ∧ TotallyDisconnectedSpace Z := by
    let _ : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
    exact ⟨FiniteDimensional.complete F Z, locallyCompactSpace_of_finiteDimensional F Z,
      ⟨isTotallyDisconnected_of_image hi.continuous.continuousOn hi.injective
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩⟩
  obtain ⟨hcomp, hlcy, htd⟩ := topology _ _ hi
  have hlocal (r : O) := (hd (x r)).choose_spec.2.2 (hnil r).1 (hnil r).2
  refine @adjointSlices F _ _ _ _ _ _ G _ _ _ _ hlc _ _ _ μ _
    Y _ _ _ hcomp hlcy htd _ hcont hcomm (J → F) _ _ _ _ _ _
    db _ _ _ _ _ _ (lieSpace m d).subtypeL ρ e χ C s L _ _ A D N Δ c a B hi hρ he he0 hexp
    (fun _ _ => rfl) hD hN hA hfix hinv (hscale _) (fun r => hz _ (hfix r)) hB ht
    (.of_forall hfull) ?_ (fun r => ⟨(hlocal r).1, hC.continuousAt, (hlocal r).2.1⟩)
    (fun n j => hL n (X j)) hsmall (by rw [hdim, ← hsum]; exact hdet) hm hr hw
  intro r
  obtain ⟨D',hD',hsur,hker⟩ := (hlocal r).2.2
  exact ⟨D', _, hD', (hd (x r)).choose_spec.1, hsur, hker.le⟩

end Langlands.Endoscopy.EvenOrthogonal
