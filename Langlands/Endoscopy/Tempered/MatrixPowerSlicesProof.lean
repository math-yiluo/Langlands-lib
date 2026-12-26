import Langlands.Endoscopy.Tempered.MatrixPowerSlicesStatement
import Langlands.Endoscopy.Tempered.TracePowerSlicesProof

/-! # Scalar-weighted matrix powers over the ground field -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory HarmonicAnalysis NormedSpace Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

set_option maxHeartbeats 2400000 in
theorem matrixPowerSlices : MatrixPowerSlicesStatement := by
  intro F E ι _ _ _ _ _ _ _ _ _ _ _ G Y _ _ hcont hcomm P n t u k d v ha hnd hv hbr hreg hsq hd
  let _ : CompleteSpace E := FiniteDimensional.complete F E
  let _ : IsUltrametricDist F := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    simpa only [← map_add, norm_algebraMap'] using
      IsUltrametricDist.norm_add_le_max (algebraMap F E x) (algebraMap F E y)
  let T := t.comp (traceLinearMap ι F E)
  let U := fun j => u j • (1 : Matrix ι ι E)
  have hu (j : Fin n) (w : Matrix ι ι E) : U j * w = u j • w := by
    unfold U
    rw [Matrix.smul_mul, one_mul]
  have hcen (j : Fin n) (w : Matrix ι ι E) : Commute (U j) w := by
    show U j * w = w * U j
    rw [hu, show U j = u j • (1 : Matrix ι ι E) from rfl, Matrix.mul_smul, mul_one]
  have hcyc (x y) : T (x * y) = T (y * x) := congrArg t (trace_mul_comm x y)
  have hi : Topology.IsEmbedding Y.subtypeL := Topology.IsEmbedding.subtypeVal
  have heq (w : Y) (j : Fin n) : U j * Y.subtypeL w ^ k j = v w j := hu _ _
  have hmem (w : Y) (j : Fin n) : U j * Y.subtypeL w ^ k j ∈ Y.subtypeL.range :=
    ⟨⟨_, hv w j⟩, (heq w j).symm⟩
  have hbr' (x z : Y) : Y.subtypeL x * Y.subtypeL z - Y.subtypeL z * Y.subtypeL x ∈
      Y.subtypeL.range := ⟨⟨_, hbr x z⟩, rfl⟩
  have hlin (x : Y) (hx : P x) : LinearIndependent F (fun j => U j * Y.subtypeL x ^ k j) := by
    simpa only [heq] using (hreg x hx).1
  have hspan (x : Y) (hx : P x) (z : Y) (hz : Commute (Y.subtypeL z) (Y.subtypeL x)) :
      Y.subtypeL z ∈ Submodule.span F (Set.range (fun j => U j * Y.subtypeL x ^ k j)) := by
    simpa only [heq] using! (hreg x hx).2 z hz
  obtain ⟨C, hc, hC, hlocal⟩ := tracePowerFrame Y.subtypeL T U k hi.injective hcyc hnd
    (fun _ j => hcen j _) hmem
  refine ⟨C, hc, ?_, ?_, ?_⟩
  · intro w z
    simpa only [hu] using! hC w z
  · intro x hx
    obtain ⟨hi', he, _⟩ := hlocal x (hbr' x) (hlin x hx) (hspan x hx)
    exact ⟨hi', he⟩
  intro _ _ μ _ _ _ db _ e s I O A D N Δ c a b X x he he0 hexp hx hD hN hA hs hdim hcount
    hX hcov hm hr hw
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  let _ : TotallyDisconnectedSpace (Matrix ι ι E) :=
    inferInstanceAs (TotallyDisconnectedSpace (ι → ι → E))
  have hρc : Continuous ρ := Units.continuous_val.comp continuous_subtype_val
  let _ : TotallyDisconnectedSpace G :=
    ⟨isTotallyDisconnected_of_image hρc.continuousOn hρ
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have topology (Z : Type) [NormedAddCommGroup Z] [NormedSpace F Z]
      [FiniteDimensional F Z] (i : Z →L[F] Matrix ι ι E) (hi : Topology.IsEmbedding i) :
      CompleteSpace Z ∧ LocallyCompactSpace Z ∧ TotallyDisconnectedSpace Z := by
    let _ : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
    exact ⟨FiniteDimensional.complete F Z, locallyCompactSpace_of_finiteDimensional F Z,
      ⟨isTotallyDisconnected_of_image hi.continuous.continuousOn hi.injective
        (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩⟩
  obtain ⟨hcomp, hlcy, htd⟩ := topology _ _ hi
  have hfix (r : O) : ∃ g : G, s ^ 2 • (g • x r) = x r := by
    obtain ⟨g, hg⟩ := hsq _ (hx r) s⁻¹
    exact ⟨g, by rw [hg, inv_pow, smul_inv_smul]⟩
  have huniq (w : Y) (C' : (Fin n → F) →L[F] Y)
      (h : ∀ z, Y.subtypeL (C' z) = ∑ j, z j • (U j * Y.subtypeL w ^ k j)) : C' = C w :=
    ContinuousLinearMap.ext fun z => hi.injective ((h z).trans (hC w z).symm)
  have hχ : (fun (w : Y) j => T (U j * Y.subtypeL w ^ (k j + 1))) =
      (fun w j => t (trace (u j • w.val ^ (k j + 1)))) := by
    funext w j
    rw [hu]
    rfl
  rw [← hχ] at hX hcov ⊢
  refine @tracePowerSlices F _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ Y _ _ _ hcomp hlcy htd _
    hcont hcomm (Matrix ι ι E) _ _ _ _ n _ _ db _ Y.subtypeL ρ e T U k s _ _ A D N Δ c a b
    hi hρ he he0 hexp ha hcyc hnd (fun _ j => hcen j _) (fun _ j => hcen j _) hmem
    (fun r => hbr' (x r)) (fun r => hlin _ (hx r)) (fun r => hspan _ (hx r))
    hD hN hA hfix hs (hdim.trans hd.symm) hcount hX hcov ?_ ?_ hw
  · exact fun r => ⟨(hm r).1, fun C' h => (huniq _ C' h).symm ▸ (hm r).2⟩
  · exact fun j C' h => (huniq _ C' h).symm ▸ hr j

end Langlands.Endoscopy.Tempered
