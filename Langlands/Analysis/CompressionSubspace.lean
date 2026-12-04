import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Analysis.HilbertSumTraceProof

/-! # Compressions to subspaces of a closed subspace

Let `D` be a complete subspace of a complex Hilbert space `E`, `B` a bounded operator on `E`, and
`B_D = P_D ∘ B ∘ ι_D` its compression to `D`. For a complete subspace `P ≤ D`, the compression of
`B_D` to `P` viewed inside `D` (`Submodule.comap D.subtype P`) is the conjugate, by the canonical
isometric equivalence, of the compression of `B` to `P` (`compression_comap_eq_isometryConj`);
hence they are trace class together and have the same trace.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.OperatorIdeals

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A subspace `P ≤ D`, viewed inside `D`, is isometrically equivalent to `P`. -/
def comapSubtypeEquiv (D P : Submodule ℂ E) (hPD : P ≤ D) :
    P ≃ₗᵢ[ℂ] Submodule.comap D.subtype P where
  toFun x := ⟨⟨x, hPD x.2⟩, x.2⟩
  invFun y := ⟨(y : D), y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp]
theorem comapSubtypeEquiv_apply_coe (D P : Submodule ℂ E) (hPD : P ≤ D) (x : P) :
    (((comapSubtypeEquiv D P hPD x : Submodule.comap D.subtype P) : D) : E) = x := rfl

/-- For `P ≤ D`, the projection onto `P` (inside `D`) of the projection onto `D` is the
projection onto `P`. -/
theorem orthogonalProjectionOnto_comap_comp (D P : Submodule ℂ E) [D.HasOrthogonalProjection]
    [P.HasOrthogonalProjection] [(Submodule.comap D.subtype P).HasOrthogonalProjection]
    (hPD : P ≤ D) (y : E) :
    (((Submodule.comap D.subtype P).orthogonalProjectionOnto (D.orthogonalProjectionOnto y) : D) :
        E) = P.starProjection y := by
  set P' := Submodule.comap D.subtype P
  have hz : P.starProjection y ∈ D := hPD (P.starProjection_apply_mem y)
  have key : P'.starProjection (D.orthogonalProjectionOnto y) = ⟨P.starProjection y, hz⟩ := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact P.starProjection_apply_mem y
    · rw [Submodule.mem_orthogonal]
      intro w hw
      have hwP : ((w : D) : E) ∈ P := hw
      have h1 : inner ℂ ((w : D) : E) (y - P.starProjection y) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hwP (P.sub_starProjection_mem_orthogonal y)
      have h2 : inner ℂ ((w : D) : E) (y - D.starProjection y) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (w : D).2 (D.sub_starProjection_mem_orthogonal y)
      rw [Submodule.coe_inner]
      have h3 : ((D.orthogonalProjectionOnto y - ⟨P.starProjection y, hz⟩ : D) : E) =
          (y - P.starProjection y) - (y - D.starProjection y) := by
        rw [Submodule.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply]
        abel
      rw [h3, inner_sub_right, h1, h2, sub_zero]
  rw [Submodule.coe_orthogonalProjectionOnto_apply, key]

/-- The compression of `B_D = P_D ∘ B ∘ ι_D` to `P ≤ D`, viewed inside `D`, is the conjugate of the
compression of `B` to `P`. -/
theorem compression_comap_eq_isometryConj (D P : Submodule ℂ E) [D.HasOrthogonalProjection]
    [P.HasOrthogonalProjection] [(Submodule.comap D.subtype P).HasOrthogonalProjection]
    (hPD : P ≤ D) (B : E →L[ℂ] E) :
    (Submodule.comap D.subtype P).orthogonalProjectionOnto ∘L
        (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL) ∘L
          (Submodule.comap D.subtype P).subtypeL =
      isometryConj (H := P) (J := Submodule.comap D.subtype P) (comapSubtypeEquiv D P hPD)
        (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (comapSubtypeEquiv D P hPD).surjective y
  rw [isometryConj_apply]
  apply Subtype.ext
  apply Subtype.ext
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    comapSubtypeEquiv_apply_coe]
  rw [orthogonalProjectionOnto_comap_comp D P hPD (B x),
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- If the compression of `B` to `P ≤ D` is trace class, so is the compression of
`B_D = P_D ∘ B ∘ ι_D` to `P` viewed inside `D`, with the same trace. -/
theorem compression_comap_traceClass (D P : Submodule ℂ E) [D.HasOrthogonalProjection]
    [P.HasOrthogonalProjection] [(Submodule.comap D.subtype P).HasOrthogonalProjection]
    [CompleteSpace P] [CompleteSpace (Submodule.comap D.subtype P)]
    (hPD : P ≤ D) (B : E →L[ℂ] E)
    (hB : IsTraceClass (E := P) (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL)) :
    IsTraceClass (E := Submodule.comap D.subtype P)
        ((Submodule.comap D.subtype P).orthogonalProjectionOnto ∘L
        (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL) ∘L
          (Submodule.comap D.subtype P).subtypeL) ∧
      operatorTrace (E := Submodule.comap D.subtype P)
        ((Submodule.comap D.subtype P).orthogonalProjectionOnto ∘L
        (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL) ∘L
          (Submodule.comap D.subtype P).subtypeL) =
        operatorTrace (E := P) (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL) := by
  rw [compression_comap_eq_isometryConj D P hPD B]
  exact ⟨isTraceClass_isometryConj _ _ hB, operatorTrace_isometryConj _ _ hB⟩

/-- A trace-class compression inside `D` has the same trace as the ambient
compression to the corresponding subspace of `E`. -/
theorem compression_traceClass_of_comap (D P : Submodule ℂ E) [CompleteSpace D]
    [CompleteSpace P] [CompleteSpace (Submodule.comap D.subtype P)]
    (hPD : P ≤ D) (B : E →L[ℂ] E)
    (hB : IsTraceClass (E := Submodule.comap D.subtype P)
      ((Submodule.comap D.subtype P).orthogonalProjectionOnto ∘L
        (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL) ∘L
          (Submodule.comap D.subtype P).subtypeL)) :
    IsTraceClass (E := P) (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL) ∧
      operatorTrace (E := P) (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL) =
        operatorTrace (E := Submodule.comap D.subtype P)
          ((Submodule.comap D.subtype P).orthogonalProjectionOnto ∘L
          (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL) ∘L
            (Submodule.comap D.subtype P).subtypeL) := by
  rw [compression_comap_eq_isometryConj D P hPD B] at hB ⊢
  have h := isTraceClass_isometryConj (comapSubtypeEquiv D P hPD).symm _ hB
  rw [isometryConj_symm] at h
  exact ⟨h, (operatorTrace_isometryConj _ _ h).symm⟩

/-- For a Hilbert sum decomposition of `D` by subspaces `P i ≤ D`, the trace of the
compression to `D` is the sum of the traces of the ambient compressions to `P i`. -/
theorem hilbertSum_trace_hasSum_comap {ι : Type*} (D : Submodule ℂ E) [CompleteSpace D]
    (P : ι → Submodule ℂ E) [∀ i, CompleteSpace (P i)]
    [∀ i, CompleteSpace (Submodule.comap D.subtype (P i))]
    (hPD : ∀ i, P i ≤ D)
    (hP : IsHilbertSum ℂ (fun i => Submodule.comap D.subtype (P i))
      (fun i => (Submodule.comap D.subtype (P i)).subtypeₗᵢ))
    (B : E →L[ℂ] E) (hB : IsTraceClass (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL)) :
    (∀ i, IsTraceClass ((P i).orthogonalProjectionOnto ∘L B ∘L (P i).subtypeL)) ∧
      HasSum (fun i => operatorTrace ((P i).orthogonalProjectionOnto ∘L B ∘L (P i).subtypeL))
        (operatorTrace (D.orthogonalProjectionOnto ∘L B ∘L D.subtypeL)) := by
  let W (i : ι) := Submodule.comap D.subtype (P i)
  have h (i : ι) := compression_traceClass_of_comap D (P i) (hPD i) B
    (isTraceClass_compression (W i) _ hB)
  exact ⟨fun i => (h i).1,
    (hilbertSum_trace_hasSum W hP _ hB).2.congr_fun fun i => (h i).2⟩

end Langlands.Analysis.OperatorIdeals
