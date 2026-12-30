import Langlands.Endoscopy.Tempered.ClassicalSeparableSlicesStatement
import Langlands.Endoscopy.Tempered.ClassicalDiscriminantSlicesProof
import Langlands.Endoscopy.Tempered.SeparableRowProof

/-! # Passing from self-dual rows to arbitrary compatible orbital measures -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis Module NormedSpace Filter
open scoped _root_.Topology Matrix.Norms.Elementwise NNReal

universe i o k
namespace ClassicalSeparableSlices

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

section
variable {F E ι J : Type} [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
  [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
  [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype J]

set_option maxHeartbeats 2600000 in
private theorem matrix (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E))
    [act : MulAction G Y] (P : Y → Prop) (β₀ : LinearMap.BilinForm F Y)
    (χ : Y → J → F) (dim : ℕ) (t : E →ₗ[F] F)
    (ha : ∀ (g : G) (y : Y), (g • y).val = g.val.val * y.val * (g⁻¹).val.val)
    (hβ : ∀ y z, β₀ y z = t (trace (y.val * z.val)))
    (hnd : ∀ y, (∀ z, β₀ y z = 0) → y = 0)
    (h : MatrixDiscriminantData.{i,o,k} G Y P β₀ χ dim) :
    MatrixSeparableData.{i,o,k} G Y P β₀ χ dim := by
  obtain ⟨hχ, hinv, d, C, hd, hC, hrow⟩ := h
  refine ⟨hχ, hinv, d, C, hd, hC, ?_⟩
  intro mG bG μ _ mY bY e ψ c A β X he he0 hexp hp
  let _ : CompleteSpace E := FiniteDimensional.complete F E
  let _ : IsUltrametricDist F := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    simpa only [← map_add, norm_algebraMap'] using
      IsUltrametricDist.norm_add_le_max (algebraMap F E x) (algebraMap F E y)
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  let T := (c : F) • t.comp (traceLinearMap ι F E)
  have hcyc (z w) : T (z * w) = T (w * z) :=
    congrArg (fun a => (c : F) * t a) (trace_mul_comm z w)
  have ht (y z) : β y z = T (y.val * z.val) := congrArg ((c : F) * ·) (hβ y z)
  obtain ⟨hsym, _, hsk, _⟩ := RowDiscriminantMass.traceFacts Y.subtype ρ T β d
    Y.subtype_injective hcyc ha hd ht
  have hl (y : Y) (hy : ∀ z, β y z = 0) : y = 0 :=
    hnd y (fun z => (mul_eq_zero.mp (show (c : F) * β₀ y z = 0 from hy z)).resolve_left
      c.ne_zero)
  have hn : β.Nondegenerate := ⟨hl, fun y hy => hl y fun z => (hsym.eq _ _).trans (hy z)⟩
  obtain ⟨hdet, a, U, hU, _, _⟩ := @separableRow.{0,0,0,i,o,k} F _ _ _ _ _ _ G _ _ _ mG bG μ
    Y _ _ _ _ mY bY act (Matrix ι ι E) _ _ _ _ A Y.subtypeL ρ e ψ β d
    Topology.IsEmbedding.subtypeVal he he0 hexp (fun j g => ha g (X j)) (fun j => hd (X j))
    hsym hn (fun j => hsk (X j)) hp
  refine ⟨hdet, a, fun j => ⟨(hU j).1, (hU j).2.1⟩, ?_⟩
  intro mb bb db _ dy s I O D N w Δ b x hdy hreg hD hN hA hs hdim hcount hX hcov hm hw
  let V := fun j => { U j with weight := w j / (a j : ℂ) }
  have hne (j) : (a j : ℂ) ≠ 0 := by exact_mod_cast (hU j).1
  have hx (j) : (V j).x = X j := (hU j).2.2.1
  have hv : (OrbitRow.mk A.count V).RegularSlices D s Δ := by
    refine @hrow mG bG μ _ mY bY mb bb db _ dy e ψ c s I O (OrbitRow.mk A.count V) D N Δ b
      he he0 hexp hdy hreg hD hN ?_ hs hdim hcount ?_ ?_ hm ?_
    · intro j l g hgl
      exact hA j l g (by simpa only [hx] using hgl)
    · intro j
      exact (congrArg χ (hx j)).trans (hX j)
    · intro y hy
      obtain ⟨j, g, hg⟩ := hcov y hy
      exact ⟨j, g, (congrArg (fun z : Y => g⁻¹ • z) (hx j)).trans hg⟩
    · intro r j hinc
      have hi := hw r j (by simpa only [hx] using hinc)
      simp only [hx]
      exact ⟨hdet j, (hU j).2.2.2.1, (congrArg (· / (a j : ℂ)) hi).trans
        (mul_div_cancel_right₀ _ (hne j))⟩
  refine SeparableRow.transfer V (A.withWeights w).term (fun j => (a j : ℂ)) D s Δ
    (fun j => (hx j).symm) (fun j => (div_mul_cancel₀ (w j) (hne j)).symm) ?_ hv
  exact fun j => SeparableRow.scale (A.term j) (U j) (a j) (hx j) (hU j).2.2.2.2.1 s
end
end ClassicalSeparableSlices

open ClassicalSeparableSlices

set_option maxHeartbeats 1800000 in
theorem classicalSeparableSlices : ClassicalSeparableSlicesStatement.{i,o,k} := by
  constructor
  · intro F _ _ _ _ _ _ m d
    let _ := evenAdjoint m d
    refine matrix _ _ _ _ _ _ LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl) ?_
      (classicalDiscriminantSlices.{i,o,k}.1 F m d)
    intro y hy
    exact Subtype.ext (EvenOrthogonal.NilConvergence.nondegenerate _ y.property
      (fun z hz => hy ⟨z, hz⟩))
  · intro F _ _ _ _ _ a _ n
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_complete F
    let := LocalField.FiniteExtension.normedField F (TraceCartan.Extension a)
    let := LocalField.FiniteExtension.normedAlgebra F (TraceCartan.Extension a)
    let := LocalField.FiniteExtension.ultrametric F (TraceCartan.Extension a)
    let := unitaryAdjoint a (n+1)
    refine matrix _ _ _ _ _ _ ((2 : F)⁻¹ • Algebra.trace F (TraceCartan.Extension a))
      (fun _ _ => rfl) (fun _ _ => div_eq_inv_mul _ _) ?_
      (classicalDiscriminantSlices.{i,o,k}.2 F a n)
    intro y hy
    exact Subtype.ext (UnitaryRegular.NilConvergence.nondegenerate _ y.property
      (fun z hz => hy ⟨z, hz⟩))

end Langlands.Endoscopy.Tempered
