import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Global.ArchimedeanBlockCompactLevi
import Langlands.Representation.Archimedean.AdmissibleProductTensor
import Langlands.Representation.Archimedean.RealLeviProducts

/-! # Finite-dimensional ranges in the archimedean compact picture -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Global.ArchimedeanCompactBlocks
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

def compactUnit (n : ℕ) :
    Matrix.unitaryGroup (Fin n) F →* unitaryCompact F n where
  toFun k := ⟨Unitary.toUnits k, k.2⟩
  map_one' := Subtype.ext (map_one Unitary.toUnits)
  map_mul' a b := Subtype.ext (map_mul Unitary.toUnits a b)

private def compactMatrix (n : ℕ) :
    unitaryCompact F n →* Matrix.unitaryGroup (Fin n) F where
  toFun k := ⟨k.val.val, k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem compactUnit_compactMatrix {n : ℕ} (k : unitaryCompact F n) :
    compactUnit n (compactMatrix n k) = k :=
  Subtype.ext (Units.ext rfl)

private theorem continuous_compactUnit (n : ℕ) :
    Continuous (compactUnit (F := F) n) :=
  continuous_unitary_toUnits.subtype_mk _

private theorem continuous_compactMatrix (n : ℕ) :
    Continuous (compactMatrix (F := F) n) :=
  (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

private theorem continuous_compactLeviEmbedding :
    Continuous (compactLeviEmbedding F B) := by
  have hq : Continuous (fun q : ∀ i, unitaryCompact F (B.size i) => fun i => (q i).val) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have h := (B.leviEmbeddingContinuous F).continuous.comp hq
  exact h.subtype_mk _

private def compactBlock (i : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix.unitaryGroup (Fin N) F :=
  (compactMatrix N).comp ((compactLeviEmbedding F B).comp
    ((MonoidHom.mulSingle (fun j => unitaryCompact F (B.size j)) i).comp
      (compactUnit (B.size i))))

private theorem continuous_compactBlock (i : Fin B.length) :
    Continuous (compactBlock (F := F) B i) :=
  (continuous_compactMatrix N).comp ((continuous_compactLeviEmbedding B).comp
    ((continuous_mulSingle i).comp (continuous_compactUnit (B.size i))))

private theorem inducingDeterminant_compact {n : ℕ} (k : unitaryCompact F n) :
    normalizedDeterminantAbs F n k.val = 1 := by
  have hu : k.val.val * k.val.valᴴ = 1 := Unitary.mul_star_self_of_mem k.2
  have hn := congrArg (fun M : Matrix (Fin n) (Fin n) F => ‖M.det‖) hu
  have hn' : ‖k.val.val.det‖ * ‖k.val.val.det‖ = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star,
      norm_one] using hn
  have hnorm : ‖k.val.val.det‖ = 1 := by
    nlinarith [norm_nonneg k.val.val.det]
  apply Units.ext
  apply NNReal.eq
  simp [normalizedDeterminantAbs_apply, hnorm]

private theorem inducingCharacter_mul_compact (s : Fin B.length → ℂ) (m : B.Levi F)
    (q : ∀ i, unitaryCompact F (B.size i)) :
    inducingCharacter B s (m * fun i => (q i).val) = inducingCharacter B s m := by
  unfold inducingCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, map_mul, inducingDeterminant_compact, mul_one]

private theorem compactRestriction_mul_compactLevi {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (q : ∀ i, unitaryCompact F (B.size i))
    (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction f (compactLeviEmbedding F B q * k) m =
      compactRestriction f k (m * fun i => (q i).val) := by
  change (inducingCharacter B s m)⁻¹ *
      f.val (B.leviEmbedding F m * (B.leviEmbedding F (fun i => (q i).val) * k.val)) =
    (inducingCharacter B s (m * fun i => (q i).val))⁻¹ *
      f.val (B.leviEmbedding F (m * fun i => (q i).val) * k.val)
  rw [inducingCharacter_mul_compact, map_mul, mul_assoc]

theorem compactRestriction_inducedRep {π : Blocks F B} {s : Fin B.length → ℂ}
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) (k : unitaryCompact F N) :
    compactRestriction (inducedRep π s q f) k = compactRestriction f (k * compactUnit N q) := by
  funext m
  change (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val * Unitary.toUnits q) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * (k.val * Unitary.toUnits q))
  rw [mul_assoc (B.leviEmbedding F m)]

private def partialEval (i : Fin B.length) (m : B.Levi F) :
    (B.Levi F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) where
  toFun f x := f (Function.update m i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem partialEval_mem {π : Blocks F B} {f : B.Levi F → ℂ} (hf : f ∈ leviProduct π)
    (i : Fin B.length) (m : B.Levi F) :
    partialEval B i m f ∈ (π i).space := by
  refine (Submodule.span_le.mpr ?_ : leviProduct π ≤ (π i).space.comap (partialEval B i m)) hf
  rintro _ ⟨v, rfl⟩
  have h : partialEval B i m (fun y => ∏ j, (v j).val (y j)) =
      (∏ j ∈ Finset.univ \ {i}, (v j).val (m j)) • (v i).val := by
    funext x
    change (∏ j, (v j).val (Function.update m i x j)) =
      (∏ j ∈ Finset.univ \ {i}, (v j).val (m j)) * (v i).val x
    rw [RealLeviProducts.prod_apply_update, mul_comm]
  change partialEval B i m (fun y => ∏ j, (v j).val (y j)) ∈ (π i).space
  rw [h]
  exact (π i).space.smul_mem _ (v i).property

section FiniteRange

variable {I W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {π : Blocks F B} (κ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) W)
  (E : I → W →ₗ[ℂ] CompactChart F B)
  (hκ : ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), Continuous fun q => ℓ (κ q w))
  (hK : ∀ t w q k, E t (κ q w) k = E t w (k * compactUnit N q))
  (hM : ∀ t w q m, E t w (compactLeviEmbedding F B q * 1) m =
    E t w 1 (m * fun i => (q i).val))
  (hLevi : ∀ t w, E t w 1 ∈ leviProduct π)

private def blockSliceMap (i : Fin B.length) (z : I × B.Levi F) :
    W →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  (partialEval B i z.2).comp ((LinearMap.proj 1).comp (E z.1))

omit [FiniteDimensional ℂ W] in
include hK hM in
private theorem blockSliceMap_equivariant (i : Fin B.length)
    (z : I × B.Levi F) (w : W) (q : Matrix.unitaryGroup (Fin (B.size i)) F) :
    blockSliceMap B E i z (κ (compactBlock B i q) w) =
      Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) (Unitary.toUnits q)
        (blockSliceMap B E i z w) := by
  classical
  let q' : ∀ j, unitaryCompact F (B.size j) := Pi.mulSingle i (compactUnit (B.size i) q)
  have hc : compactUnit N (compactBlock B i q) = compactLeviEmbedding F B q' :=
    compactUnit_compactMatrix _
  funext x
  change E z.1 (κ (compactBlock B i q) w) 1 (Function.update z.2 i x) =
    E z.1 w 1 (Function.update z.2 i (x * Unitary.toUnits q))
  calc
    _ = E z.1 w (compactLeviEmbedding F B q' * 1) (Function.update z.2 i x) := by
      rw [hK, one_mul, hc, mul_one]
    _ = _ := by
      rw [hM]
      apply congrArg (E z.1 w 1)
      funext j
      by_cases hj : j = i
      · subst j
        simp [q', compactUnit]
      · simp [q', hj]

include hK hM hLevi in
private theorem blockSliceMap_mem_KFinite (i : Fin B.length) (z : I × B.Levi F) (w : W) :
    blockSliceMap B E i z w ∈ (π i).KFinite := by
  refine ⟨partialEval_mem B (hLevi z.1 w) i z.2, (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  refine Submodule.finiteDimensional_of_le
    (S₂ := (blockSliceMap B E i z).range) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, rfl⟩
  refine ⟨κ (compactBlock B i (compactMatrix (B.size i) q)) w, ?_⟩
  rw [blockSliceMap_equivariant B κ E hK hM]
  have hq : Unitary.toUnits (compactMatrix (B.size i) q) = q.val :=
    congrArg Subtype.val (compactUnit_compactMatrix q)
  rw [hq]

include hκ hK hM hLevi in
private theorem exists_blockSliceSpace (i : Fin B.length)
    (hadm : IsAdmissibleGKModule (π i).gkRep) :
    ∃ (L : Submodule ℂ (GeneralLinear (B.size i) F → ℂ)), FiniteDimensional ℂ L ∧
      ∀ t w m, partialEval B i m (E t w 1) ∈ L := by
  classical
  let e : W →ₗ[ℂ] ((I × B.Levi F) → (π i).KFinite) :=
    LinearMap.pi fun z => (blockSliceMap B E i z).codRestrict (π i).KFinite
      (blockSliceMap_mem_KFinite B κ E hK hM hLevi i z)
  let ρ : Representation ℂ (Matrix.unitaryGroup (Fin (B.size i)) F) W :=
    κ.comp (compactBlock B i)
  have he (q : Matrix.unitaryGroup (Fin (B.size i)) F) (w : W) (z : I × B.Levi F) :
      e (ρ q w) z = (π i).gkRep q (e w z) :=
    Subtype.ext (blockSliceMap_equivariant B κ E hK hM i z w q)
  have hρ (w : W) (ℓ : W →ₗ[ℂ] ℂ) : Continuous fun q => ℓ (ρ q w) :=
    (hκ w ℓ).comp (continuous_compactBlock B i)
  let b := Module.finBasis ℂ W
  let S (j : Fin (Module.finrank ℂ W)) : Submodule ℂ (π i).KFinite :=
    Submodule.span ℂ (Set.range (e (b j)))
  let (j : Fin (Module.finrank ℂ W)) : FiniteDimensional ℂ (S j) :=
    finiteDimensional_span_range_of_compactCoordinates ρ (π i).gkRep hadm hρ e he (b j)
      (show FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ (b j)) from inferInstance)
  refine ⟨(⨆ j, S j).map (π i).KFinite.subtype, inferInstance, ?_⟩
  intro t w m
  refine ⟨e w (t, m), ?_, rfl⟩
  rw [← b.sum_repr w]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨(t, m), rfl⟩))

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

include hκ hK hM hLevi in
private theorem exists_chartSpace (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep) (w : W) :
    ∃ (L : Submodule ℂ (CompactChart F B)), FiniteDimensional ℂ L ∧ ∀ t, E t w ∈ L := by
  classical
  choose L hL hslice using fun i => exists_blockSliceSpace B κ E hκ hK hM hLevi i (hadm i)
  let : ∀ i, FiniteDimensional ℂ (L i) := hL
  let V := RealLeviProducts.prodSpan L
  let : FiniteDimensional ℂ V := finiteDimensional_prodSpan L
  have hV (t : I) (v : W) : E t v 1 ∈ V :=
    RealLeviProducts.mem_prodSpan L (E t v 1) fun m i => hslice i t v m
  let A (t : I) : W →ₗ[ℂ] V := ((LinearMap.proj 1).comp (E t)).codRestrict V (hV t)
  let Ψ : (W →ₗ[ℂ] V) →ₗ[ℂ] CompactChart F B :=
    { toFun := fun T k m => (T (κ (compactMatrix N k) w)).val m
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨Ψ.range, inferInstance, fun t => ⟨A t, ?_⟩⟩
  funext k
  change E t (κ (compactMatrix N k) w) 1 = E t w k
  rw [hK, one_mul, compactUnit_compactMatrix]

end FiniteRange

/-- Block induction of compact-admissible blocks is compact-admissible. -/
theorem inducedRep_isAdmissibleGKModule {π : Blocks F B}
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep) (s : Fin B.length → ℂ) :
    IsAdmissibleGKModule (inducedRep π s) := by
  intro d τ hτ
  let H := gkIntertwiners (inducedRep π s) d τ
  let e : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
  let κ : Representation ℂ (Matrix.unitaryGroup (Fin N) F) (Fin d → ℂ) :=
    e.toMonoidHom.comp τ
  let E (T : H) : (Fin d → ℂ) →ₗ[ℂ] CompactChart F B := compactRestriction.comp T.val
  have hκ (v : Fin d → ℂ) (ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ) : Continuous fun q => ℓ (κ q v) := by
    change Continuous fun q => ℓ (τ q *ᵥ v)
    exact ℓ.continuous_of_finiteDimensional.comp (hτ.matrix_mulVec continuous_const)
  have hK (T : H) (v : Fin d → ℂ) (q : Matrix.unitaryGroup (Fin N) F) (k : unitaryCompact F N) :
      E T (κ q v) k = E T v (k * compactUnit N q) := by
    change compactRestriction (T.1 (τ q *ᵥ v)) k = _
    rw [T.2 q v]
    exact compactRestriction_inducedRep B q (T.1 v) k
  have hM (T : H) (v : Fin d → ℂ) (q : ∀ i, unitaryCompact F (B.size i)) (m : B.Levi F) :
      E T v (compactLeviEmbedding F B q * 1) m = E T v 1 (m * fun i => (q i).val) :=
    compactRestriction_mul_compactLevi B (T.1 v) q 1 m
  have hLevi (T : H) (v : Fin d → ℂ) : E T v 1 ∈ leviProduct π :=
    ((T.1 v).property.1.2 []).2 _
  let b := Pi.basisFun ℂ (Fin d)
  choose L hL hchart using fun j => exists_chartSpace B κ E hκ hK hM hLevi hadm (b j)
  let : ∀ j, FiniteDimensional ℂ (L j) := hL
  let Φ : H →ₗ[ℂ] (∀ j, L j) := {
    toFun T j := ⟨E T (b j), hchart j T⟩
    map_add' T U := by
      funext j
      apply Subtype.ext
      change compactRestriction (T.1 (b j) + U.1 (b j)) = _
      exact map_add compactRestriction _ _
    map_smul' c T := by
      funext j
      apply Subtype.ext
      change compactRestriction (c • T.1 (b j)) = _
      exact map_smul compactRestriction _ _ }
  refine Module.Finite.of_injective Φ ?_
  intro T U h
  apply Subtype.ext
  apply b.ext
  intro j
  apply compactRestriction_injective (π := π) s
  exact congrArg (fun z : ∀ j, L j => (z j).val) h

/-- Varying one Levi coordinate of the slice at a compact element gives a
compact-finite vector of the corresponding inducing block. -/
theorem compactRestriction_partialEval_mem_KFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) (i : Fin B.length) (m : B.Levi F) :
    (fun x => compactRestriction f k (Function.update m i x)) ∈ (π i).KFinite := by
  let ρ := inducedRep π s
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let : FiniteDimensional ℂ S.toSubmodule :=
    kFiniteRep_isFiniteVector (inducedSpace π s)
      (fun q _ _ hf => rightTranslation_mem_inducedSpace hf q) f
  let E (_ : Unit) : S.toSubmodule →ₗ[ℂ] CompactChart F B :=
    compactRestriction.comp S.toSubmodule.subtype
  have hK (t : Unit) (w : S.toSubmodule) (q : Matrix.unitaryGroup (Fin N) F)
      (j : unitaryCompact F N) :
      E t (S.toRepresentation q w) j = E t w (j * compactUnit N q) :=
    compactRestriction_inducedRep B q w.val j
  have hM (t : Unit) (w : S.toSubmodule) (q : ∀ i, unitaryCompact F (B.size i)) (m : B.Levi F) :
      E t w (compactLeviEmbedding F B q * 1) m = E t w 1 (m * fun i => (q i).val) :=
    compactRestriction_mul_compactLevi B w.val q 1 m
  have hLevi (t : Unit) (w : S.toSubmodule) : E t w 1 ∈ leviProduct π :=
    (w.val.property.1.2 []).2 _
  let w : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  have hk : E () (S.toRepresentation (compactMatrix N k) w) 1 = compactRestriction f k := by
    rw [hK () w, one_mul, compactUnit_compactMatrix]
    rfl
  rw [← hk]
  exact blockSliceMap_mem_KFinite B S.toRepresentation E hK hM hLevi i ((), m)
    (S.toRepresentation (compactMatrix N k) w)

theorem changeExponents_inducedRep_of_unitary {π : Blocks F B} {s t : Fin B.length → ℂ}
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    changeExponents B π s t (inducedRep π s q f) =
      inducedRep π t q (changeExponents B π s t f) := by
  apply compactRestriction_injective (π := π) t
  funext k
  simp only [compactRestriction_changeExponents, compactRestriction_inducedRep]

/-- For a fixed compact restriction, the numerator charts of an intertwining family into
admissible blocks take values in one finite-dimensional space. -/
theorem MeromorphicFamily.exists_finiteDimensional_chartNumerator_range
    {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ∃ (L : Submodule ℂ (CompactChart F B')), FiniteDimensional ℂ L ∧
      ∀ t, P.chartNumerator t (compactRestriction f) ∈ L := by
  let ρ := inducedRep π s
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let : FiniteDimensional ℂ S.toSubmodule :=
    kFiniteRep_isFiniteVector (inducedSpace π s) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) f
  let A (t : ι → ℂ) : S.toSubmodule →ₗ[ℂ] inducedKFinite π' (θ' t) :=
    (P.num t).val.comp ((changeExponents B π s (θ t)).comp S.toSubmodule.subtype)
  let E (t : ι → ℂ) := compactRestriction.comp (A t)
  have he (t : ι → ℂ) (w : S.toSubmodule) :
      E t w = P.chartNumerator t (compactRestriction w.val) := by
    change compactRestriction ((P.num t).val (changeExponents B π s (θ t) w.val)) = _
    rw [P.chart, compactRestriction_changeExponents]
  have hS (w : S.toSubmodule) (ℓ : S.toSubmodule →ₗ[ℂ] ℂ) :
      Continuous fun q => ℓ (S.toRepresentation q w) := by
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    have h (q : Matrix.unitaryGroup (Fin N) F) :
        ℓ (S.toRepresentation q w) = ℓ' (ρ q w.val) := by
      rw [← hℓ']
      rfl
    simp only [h]
    exact kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) w.val ℓ'
  have hK (t : ι → ℂ) (w : S.toSubmodule) (q : Matrix.unitaryGroup (Fin N) F)
      (k : unitaryCompact F N) :
      E t (S.toRepresentation q w) k = E t w (k * compactUnit N q) := by
    have hq := (HarishChandraPair.mem_coefficientIntertwiners.mp (P.num t).property).1 q
    change compactRestriction ((P.num t).val (changeExponents B π s (θ t) (ρ q w.val))) k = _
    rw [changeExponents_inducedRep_of_unitary, hq, compactRestriction_inducedRep]
    rfl
  have hM (t : ι → ℂ) (w : S.toSubmodule) (q : ∀ i, unitaryCompact F (B'.size i)) (m : B'.Levi F) :
      E t w (compactLeviEmbedding F B' q * 1) m = E t w 1 (m * fun i => (q i).val) :=
    compactRestriction_mul_compactLevi B' (A t w) q 1 m
  have hLevi (t : ι → ℂ) (w : S.toSubmodule) : E t w 1 ∈ leviProduct π' :=
    ((A t w).property.1.2 []).2 _
  let w : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  obtain ⟨L, hL, h⟩ := exists_chartSpace B' S.toRepresentation E hS hK hM hLevi hadm w
  exact ⟨L, hL, fun t => he t w ▸ h t⟩

/-- On the compact restriction of an induced vector, a composite of two numerator charts
has holomorphic evaluations in the spectral parameter. -/
theorem MeromorphicFamily.differentiable_comp_chartNumerator
    {ι η : Type} [Fintype ι] [Fintype η] {B' B'' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {π'' : Blocks F B''}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    {ψ : (η → ℂ) → Fin B'.length → ℂ} {ψ' : (η → ℂ) → Fin B''.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (Q : MeromorphicFamily π' π'' ψ ψ')
    (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep)
    {u : (ι → ℂ) → η → ℂ} (hu : Differentiable ℂ u)
    {s : Fin B.length → ℂ} (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B''.Levi F) :
    Differentiable ℂ fun t =>
      Q.chartNumerator (u t) (P.chartNumerator t (compactRestriction f)) k m := by
  obtain ⟨L, hL, hP⟩ := P.exists_finiteDimensional_chartNumerator_range B hadm s f
  let g (t : ι → ℂ) := P.chartNumerator t (compactRestriction f)
  let U : CompactChart F B' →ₗ[ℂ] ((unitaryCompact F N × B'.Levi F) → ℂ) :=
    { toFun := Function.uncurry
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨J, _, p, b, _, hb⟩ := RealLeviProducts.exists_interp (L.map U)
  have hg (t : ι → ℂ) : g t = ∑ j, g t (p j).1 (p j).2 • Function.curry (b j) := by
    have h := hb (U (g t)) (Submodule.mem_map_of_mem (hP t))
    funext k' m'
    have h' := congrFun h (k', m')
    simpa only [Finset.sum_apply, Pi.smul_apply, U, LinearMap.coe_mk, AddHom.coe_mk,
      Function.uncurry, Function.curry] using h'
  have he (t : ι → ℂ) :
      Q.chartNumerator (u t) (g t) k m =
        ∑ j, g t (p j).1 (p j).2 * Q.chartNumerator (u t) (Function.curry (b j)) k m := by
    conv_lhs => rw [hg t]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change Differentiable ℂ (fun t => Q.chartNumerator (u t) (g t) k m)
  rw [funext he]
  exact Differentiable.fun_sum fun j _ =>
    (P.chartNumerator_differentiable (compactRestriction f) (p j).1 (p j).2).mul
      ((Q.chartNumerator_differentiable (Function.curry (b j)) k m).comp hu)

end Langlands.NormalizedIntertwining.Archimedean
