import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.Archimedean.AdmissibleProductTensor
import Langlands.Representation.Archimedean.RealLeviProducts

/-! # Admissibility of archimedean normalized induction -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Global.ArchimedeanCompactBlocks
open LeviTensor
open scoped Matrix

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

private def admissibilityCompactUnit (n : ℕ) :
    Matrix.unitaryGroup (Fin n) F →* unitaryCompact F n where
  toFun k := ⟨Unitary.toUnits k, k.2⟩
  map_one' := Subtype.ext (map_one Unitary.toUnits)
  map_mul' a b := Subtype.ext (map_mul Unitary.toUnits a b)

private def compactMatrix (n : ℕ) :
    unitaryCompact F n →* Matrix.unitaryGroup (Fin n) F where
  toFun k := ⟨k.val.val, k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def compactBlock (i : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix.unitaryGroup (Fin N) F :=
  (compactMatrix N).comp ((compactLeviEmbedding F B).comp
    ((MonoidHom.mulSingle (fun j => unitaryCompact F (B.size j)) i).comp
      (admissibilityCompactUnit (B.size i))))

private theorem continuous_compactBlock (i : Fin B.length) :
    Continuous (compactBlock (F := F) B i) := by
  have hunit : Continuous (admissibilityCompactUnit (F := F) (B.size i)) :=
    continuous_unitary_toUnits.subtype_mk _
  have hq : Continuous (fun q : ∀ i, unitaryCompact F (B.size i) => fun i => (q i).val) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hlevi : Continuous (compactLeviEmbedding F B) :=
    ((B.leviEmbeddingContinuous F).continuous.comp hq).subtype_mk _
  have hmatrix : Continuous (compactMatrix (F := F) N) :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  exact hmatrix.comp (hlevi.comp ((continuous_mulSingle i).comp hunit))

variable {B} {π : Blocks F B} {s : Fin B.length → ℂ}
  {d : ℕ} {τ : Matrix.unitaryGroup (Fin N) F →* Matrix (Fin d) (Fin d) ℂ}

set_option maxHeartbeats 600000 in
private theorem exists_blockSliceSpace (hτ : Continuous τ) (i : Fin B.length)
    (hadm : IsAdmissibleGKModule (π i).gkRep) :
    ∃ (L : Submodule ℂ (GeneralLinear (B.size i) F → ℂ)), FiniteDimensional ℂ L ∧
      ∀ (T : gkIntertwiners (inducedRep π s) d τ) w m,
        slicePartial s 1 i m (T.val w).val ∈ L := by
  classical
  let I := gkIntertwiners (inducedRep π s) d τ
  let ρ := (KFiniteDual.matrixRep τ).comp (compactBlock B i)
  let e : (Fin d → ℂ) →ₗ[ℂ] ((I × B.Levi F) → (π i).KFinite) :=
    LinearMap.pi fun (T, m) =>
      ((slicePartial s 1 i m).comp ((inducedKFinite π s).subtype.comp T.val)).codRestrict
        (π i).KFinite (fun w => slice_partial_mem_KFinite (T.val w) 1 i m)
  have he (q : Matrix.unitaryGroup (Fin (B.size i)) F) (w : Fin d → ℂ) (z : I × B.Levi F) :
      e (ρ q w) z = (π i).gkRep q (e w z) := by
    obtain ⟨T, m⟩ := z
    let q' : ∀ j, unitaryCompact F (B.size j) := Pi.mulSingle i (admissibilityCompactUnit (B.size i) q)
    let l : B.Levi F := fun j => (q' j).val
    have hl : l ∈ leviCompact F B := by
      rw [leviCompact, Subgroup.mem_pi]
      exact fun j _ => (q' j).2
    have hu : Unitary.toUnits (compactBlock B i q) = B.leviEmbedding F l := Units.ext rfl
    have hm (x : GeneralLinear (B.size i) F) :
        Function.update m i (x * Unitary.toUnits q) = Function.update m i x * l := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [l, q', admissibilityCompactUnit]
      · simp [l, q', hj]
    apply Subtype.ext
    funext x
    change slice B s ((T.val (τ (compactBlock B i q) *ᵥ w)).val) 1 (Function.update m i x) =
      slice B s (T.val w).val 1 (Function.update m i (x * Unitary.toUnits q))
    rw [T.property, hm]
    change (inducingCharacter B s (Function.update m i x))⁻¹ *
      (T.val w).val (B.leviEmbedding F (Function.update m i x) * 1 *
        Unitary.toUnits (compactBlock B i q)) = _
    rw [slice, inducingCharacter_mul, inducingCharacter_eq_one s hl, mul_one, hu, map_mul, mul_one,
      mul_one]
  have hρ (w : Fin d → ℂ) (ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ) : Continuous fun q => ℓ (ρ q w) :=
    ℓ.continuous_of_finiteDimensional.comp
      ((KFiniteDual.continuous_matrixRep hτ).comp
        ((continuous_compactBlock B i).prodMk continuous_const))
  let b := Pi.basisFun ℂ (Fin d)
  let S (j : Fin d) : Submodule ℂ (π i).KFinite := Submodule.span ℂ (Set.range (e (b j)))
  let (j : Fin d) : FiniteDimensional ℂ (S j) :=
    finiteDimensional_span_range_of_compactCoordinates ρ (π i).gkRep hadm hρ e he (b j)
      (show FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ (b j)) from inferInstance)
  refine ⟨(⨆ j, S j).map (π i).KFinite.subtype, inferInstance, ?_⟩
  intro T w m
  refine ⟨e w (T, m), ?_, rfl⟩
  rw [← b.sum_repr w]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨(T, m), rfl⟩))

private theorem finiteDimensional_prodSpan {c : ℕ} {α : Fin c → Type}
    (L : ∀ j, Submodule ℂ (α j → ℂ)) [∀ j, FiniteDimensional ℂ (L j)] :
    FiniteDimensional ℂ (RealLeviProducts.prodSpan L) := by
  classical
  let b (i : Fin c) := Module.finBasis ℂ (L i)
  let g (j : ∀ i, Fin (Module.finrank ℂ (L i))) (m : ∀ i, α i) :=
    ∏ i, (b i (j i)).val (m i)
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range g))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨f, hf, rfl⟩
  let a (i : Fin c) := (b i).repr ⟨f i, hf i⟩
  have hf' (i : Fin c) (x : α i) : f i x = ∑ j, a i j * (b i j).val x := by
    have h := congrArg (fun v : L i => v.val x) ((b i).sum_repr ⟨f i, hf i⟩)
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, a] using h.symm
  have hprod : (fun m => ∏ i, f i (m i)) = ∑ j, (∏ i, a i (j i)) • g j := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, ← Finset.prod_mul_distrib]
    simp only [hf', Fintype.prod_sum]
  rw [hprod]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A normalized induction of admissible blocks is admissible. -/
theorem isAdmissibleGKModule_inducedRep (s : Fin B.length → ℂ)
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep) :
    IsAdmissibleGKModule (inducedRep π s) := by
  intro d τ hτ
  let I := gkIntertwiners (inducedRep π s) d τ
  choose L hL hslice using fun i => exists_blockSliceSpace (s := s) hτ i (hadm i)
  let : ∀ i, FiniteDimensional ℂ (L i) := hL
  let V := RealLeviProducts.prodSpan L
  let : FiniteDimensional ℂ V := finiteDimensional_prodSpan L
  let E (T : I) : (Fin d → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) :=
    (sliceLinear s 1).comp ((inducedKFinite π s).subtype.comp T.val)
  have hV (T : I) (w : Fin d → ℂ) : E T w ∈ V :=
    RealLeviProducts.mem_prodSpan L (E T w) fun m i => hslice i T w m
  let P : I →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun T => (E T).codRestrict V (hV T)
      map_add' := fun T R => LinearMap.ext fun w => Subtype.ext (by
        change (sliceLinear s 1) ((T.val w).val + (R.val w).val) =
          (sliceLinear s 1) (T.val w).val + (sliceLinear s 1) (R.val w).val
        rw [map_add])
      map_smul' := fun c T => LinearMap.ext fun w => Subtype.ext (by
        change (sliceLinear s 1) (c • (T.val w).val) =
          (RingHom.id ℂ) c • (sliceLinear s 1) (T.val w).val
        rw [map_smul, RingHom.id_apply]) }
  refine Module.Finite.of_injective P ?_
  intro T R hTR
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  apply compactRestriction_injective s
  funext k
  let q : Matrix.unitaryGroup (Fin N) F := ⟨k.val.val, k.2⟩
  have hq : Unitary.toUnits q = k.val := Units.ext rfl
  have hs (A : I) : E A (τ q *ᵥ w) = compactRestriction (A.val w) k := by
    change slice B s (A.val (τ q *ᵥ w)).val 1 = slice B s (A.val w).val k.val
    rw [A.property, slice_eq_slice_rightTranslation s (A.val w).val, ← hq]
    rfl
  rw [← hs T, ← hs R]
  exact congrArg (fun H : (Fin d → ℂ) →ₗ[ℂ] V => (H (τ q *ᵥ w)).val) hTR

end Langlands.NormalizedIntertwining.Archimedean
