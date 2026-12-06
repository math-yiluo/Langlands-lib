import Langlands.Representation.KFiniteDual
import Langlands.Representation.Unitary.CompactIsometricAverage
import Mathlib.Analysis.Convex.Integral

/-! # Compact admissibility and recovery in a dense completion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000
set_option Elab.async false

namespace Langlands.Archimedean

open MeasureTheory
open scoped Matrix

universe uK uV uE

variable {K : Type uK} [Group K] [TopologicalSpace K]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Postcomposition by the original compact-equivariant embedding. -/
def compactIntertwinerMap (κ : Representation ℂ K V) (π : K →* (E →L[ℂ] E))
    (j : V →ₗ[ℂ] E) (hj : ∀ k x, j (κ k x) = π k (j x))
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    gkIntertwiners κ d τ →ₗ[ℂ] gkIntertwiners (linearRepresentation π) d τ where
  toFun T := ⟨j.comp T.val, fun k x => by
    change j (T.val (τ k *ᵥ x)) = π k (j (T.val x))
    rw [T.property k x, hj]⟩
  map_add' T U := by
    apply Subtype.ext
    exact LinearMap.ext fun x => j.map_add (T.val x) (U.val x)
  map_smul' c T := by
    apply Subtype.ext
    exact LinearMap.ext fun x => j.map_smul c (T.val x)

section Average

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K]
  (π : K →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)
  {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)

local notation "ν" => Langlands.Analysis.compactProbabilityHaar K
local notation "D" => (Fin d → ℂ)
local notation "basis" => (Pi.basisFun ℂ (Fin d))

include hπ hτ

omit [CompleteSpace E] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] in
private theorem continuous_conjugate (T : D →ₗ[ℂ] E) (x : D) :
    Continuous (fun k : K => π k (T (τ k⁻¹ *ᵥ x))) := by
  have hx : Continuous (fun k : K => τ k⁻¹ *ᵥ x) :=
    (hτ.comp continuous_inv).matrix_mulVec continuous_const
  exact Continuous.comp hπ (continuous_id.prodMk (T.continuous_of_finiteDimensional.comp hx))

omit [CompleteSpace E] [SecondCountableTopology K] in
private theorem integrable_conjugate (T : D →ₗ[ℂ] E) (x : D) :
    Integrable (fun k : K => π k (T (τ k⁻¹ *ᵥ x))) ν :=
  (continuous_conjugate π hπ τ hτ T x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def averageMap (T : D →ₗ[ℂ] E) : D →ₗ[ℂ] E where
  toFun x := ∫ k : K, π k (T (τ k⁻¹ *ᵥ x)) ∂ν
  map_add' x y := by
    simp only [Matrix.mulVec_add, map_add]
    exact integral_add (integrable_conjugate π hπ τ hτ T x)
      (integrable_conjugate π hπ τ hτ T y)
  map_smul' c x := by
    simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]
    exact integral_smul c _

omit [SecondCountableTopology K] in
private theorem averageMap_intertwines (T : D →ₗ[ℂ] E) (h : K) (x : D) :
    averageMap π hπ τ hτ T (τ h *ᵥ x) = π h (averageMap π hπ τ hτ T x) := by
  change (∫ k : K, π k (T (τ k⁻¹ *ᵥ (τ h *ᵥ x))) ∂ν) =
    π h (∫ k : K, π k (T (τ k⁻¹ *ᵥ x)) ∂ν)
  rw [← (π h).integral_comp_comm (integrable_conjugate π hπ τ hτ T x)]
  rw [← integral_mul_left_eq_self (μ := ν)
    (fun k : K => π k (T (τ k⁻¹ *ᵥ (τ h *ᵥ x)))) h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  change π (h * k) (T (τ (h * k)⁻¹ *ᵥ (τ h *ᵥ x))) = π h (π k (T (τ k⁻¹ *ᵥ x)))
  rw [Matrix.mulVec_mulVec, ← τ.map_mul, mul_inv_rev, inv_mul_cancel_right, π.map_mul]
  rfl

omit [SecondCountableTopology K] in
private theorem averageMap_eq_of_intertwines
    (T : gkIntertwiners (linearRepresentation π) d τ) :
    averageMap π hπ τ hτ T.val = T.val := by
  apply LinearMap.ext
  intro x
  change (∫ k : K, π k (T.val (τ k⁻¹ *ᵥ x)) ∂ν) = T.val x
  have h (k : K) : π k (T.val (τ k⁻¹ *ᵥ x)) = T.val x := by
    rw [T.property k⁻¹ x]
    change (π k * π k⁻¹) (T.val x) = T.val x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  simp only [h, integral_const, probReal_univ, one_smul]

omit [CompleteSpace E] [SecondCountableTopology K] in
private theorem averageMap_continuous_columns (x : D) :
    Continuous (fun w : Fin d → E => averageMap π hπ τ hτ ((basis).constr ℂ w) x) := by
  let F (w : Fin d → E) (k : K) := π k (((basis).constr ℂ w) (τ k⁻¹ *ᵥ x))
  have hτx : Continuous (fun k : K => τ k⁻¹ *ᵥ x) :=
    (hτ.comp continuous_inv).matrix_mulVec continuous_const
  have hF : Continuous F.uncurry := by
    apply Continuous.comp hπ (continuous_snd.prodMk ?_)
    simp only [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hτx.comp continuous_snd)).smul
        ((continuous_apply i).comp continuous_fst)
  change Continuous (fun w => ∫ k, F w k ∂ν)
  exact continuousOn_univ.mp <| continuousOn_integral_of_compact_support
    isCompact_univ hF.continuousOn (fun _ _ _ hk => (hk (Set.mem_univ _)).elim)

omit [SecondCountableTopology K] in
private theorem averageMap_lifts (κ : Representation ℂ K V) (j : V →ₗ[ℂ] E)
    (hj : ∀ k x, j (κ k x) = π k (j x)) (hinj : Function.Injective j)
    (hfin : ∀ x, FiniteVectors.IsFiniteVector κ x) (v : Fin d → V) :
    ∃ L : gkIntertwiners κ d τ,
      j.comp L.val = averageMap π hπ τ hτ ((basis).constr ℂ (j ∘ v)) := by
  let W : Submodule ℂ E := ⨆ i, (FiniteVectors.orbitSpan κ (v i)).map j
  have (i : Fin d) : FiniteDimensional ℂ (FiniteVectors.orbitSpan κ (v i)) := hfin (v i)
  have : FiniteDimensional ℂ W := inferInstanceAs (FiniteDimensional ℂ
    (⨆ i, (FiniteVectors.orbitSpan κ (v i)).map j : Submodule ℂ E))
  have hle : W ≤ LinearMap.range j := iSup_le fun _ => LinearMap.map_le_range
  let T : D →ₗ[ℂ] E := (basis).constr ℂ (j ∘ v)
  let B := averageMap π hπ τ hτ T
  have hmem (x : D) : B x ∈ LinearMap.range j := by
    apply hle
    change (∫ k : K, π k (T (τ k⁻¹ *ᵥ x)) ∂ν) ∈ W
    apply (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional _
      (integrable_conjugate π hπ τ hτ T x)
    apply Filter.Eventually.of_forall
    intro k
    change π k (T (τ k⁻¹ *ᵥ x)) ∈ W
    simp only [T, Module.Basis.constr_apply_fintype, map_sum, map_smul, Function.comp_apply]
    exact W.sum_mem fun i _ => W.smul_mem _ <| by
      rw [← hj]
      exact (le_iSup (fun i => (FiniteVectors.orbitSpan κ (v i)).map j) i)
        (Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan κ k (v i)))
  let L := B.codRestrictOfInjective j hinj hmem
  have hL (x : D) : j (L x) = B x := LinearMap.codRestrictOfInjective_comp_apply B j hinj hmem x
  refine ⟨⟨L, fun k x => hinj ?_⟩, LinearMap.ext hL⟩
  rw [hL, hj, hL]
  exact averageMap_intertwines π hπ τ hτ T k x

omit [SecondCountableTopology K] in
private theorem compactIntertwinerMap_surjective_of_lifts
    (κ : Representation ℂ K V) (j : V →ₗ[ℂ] E) (hj : ∀ k x, j (κ k x) = π k (j x))
    (hd : DenseRange j) (hadm : IsAdmissibleGKModule κ)
    (hlift : ∀ v : Fin d → V, ∃ L : gkIntertwiners κ d τ,
      j.comp L.val = averageMap π hπ τ hτ ((basis).constr ℂ (j ∘ v))) :
    Function.Surjective (compactIntertwinerMap κ π j hj τ) := by
  intro T
  let columns : gkIntertwiners κ d τ →ₗ[ℂ] (Fin d → E) := {
    toFun L i := j (L.val (basis i))
    map_add' L M := funext fun i => j.map_add (L.val (basis i)) (M.val (basis i))
    map_smul' c L := funext fun i => j.map_smul c (L.val (basis i)) }
  let A (w : Fin d → E) (i : Fin d) := averageMap π hπ τ hτ ((basis).constr ℂ w) (basis i)
  have hA : Continuous A :=
    continuous_pi fun i => averageMap_continuous_columns π hπ τ hτ (basis i)
  have : FiniteDimensional ℂ (gkIntertwiners κ d τ) := hadm d τ hτ
  have hclosed : IsClosed (LinearMap.range columns : Set (Fin d → E)) :=
    (LinearMap.range columns).closed_of_finiteDimensional
  have hdpi : DenseRange (fun v : Fin d → V => j ∘ v) :=
    DenseRange.piMap (fun _ : Fin d => hd)
  have hall (w : Fin d → E) : A w ∈ LinearMap.range columns := by
    refine hdpi.induction_on w (hclosed.preimage hA) fun v => ?_
    obtain ⟨L, hL⟩ := hlift v
    exact ⟨L, funext fun i => LinearMap.congr_fun hL (basis i)⟩
  obtain ⟨L, hL⟩ := hall (fun i => T.val (basis i))
  rw [show A (fun i => T.val (basis i)) = fun i => T.val (basis i) by
    funext i
    simp only [A, Module.Basis.constr_self, averageMap_eq_of_intertwines π hπ τ hτ T]] at hL
  refine ⟨L, Subtype.ext ((basis).ext fun i => ?_)⟩
  exact congrFun hL i

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- On a dense compact-finite admissible carrier, postcomposition identifies every
finite-dimensional compact intertwiner with one into the completion. -/
theorem compactIntertwinerMap_bijective (κ : Representation ℂ K V) (j : V →ₗ[ℂ] E)
    (hj : ∀ k x, j (κ k x) = π k (j x)) (hinj : Function.Injective j) (hd : DenseRange j)
    (hfin : ∀ x, FiniteVectors.IsFiniteVector κ x) (hadm : IsAdmissibleGKModule κ)
    (hnorm : ∀ k x, ‖π k x‖ = ‖x‖) : Function.Bijective (compactIntertwinerMap κ π j hj τ) := by
  refine ⟨?_, compactIntertwinerMap_surjective_of_lifts π hπ τ hτ κ j hj hd hadm
    (averageMap_lifts π hπ τ hτ κ j hj hinj hfin)⟩
  intro T U h
  apply Subtype.ext
  exact LinearMap.ext fun x =>
    hinj (congrArg (fun L : gkIntertwiners (linearRepresentation π) d τ => L.val x) h)

omit [SecondCountableTopology K] in
private theorem compactIntertwinerMap_surjective_of_dense
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (κ : K →* (U →L[ℂ] U)) (hκ : IsContinuousRepresentation κ)
    (J : U →L[ℂ] E) (hJ : ∀ k x, J (κ k x) = π k (J x))
    (hd : DenseRange J) (hadm : IsAdmissibleGKModule (linearRepresentation κ)) :
    Function.Surjective (compactIntertwinerMap (linearRepresentation κ) π J.toLinearMap hJ τ) := by
  apply compactIntertwinerMap_surjective_of_lifts π hπ τ hτ _ _ hJ hd hadm
  intro v
  let T := (basis).constr ℂ v
  have hT : J.toLinearMap.comp T = (basis).constr ℂ (J.toLinearMap ∘ v) := by
    apply (basis).ext
    intro i
    simp [T]
  refine ⟨⟨averageMap κ hκ τ hτ T, averageMap_intertwines κ hκ τ hτ T⟩, ?_⟩
  apply LinearMap.ext
  intro x
  change J (∫ k : K, κ k (T (τ k⁻¹ *ᵥ x)) ∂ν) =
    ∫ k : K, π k (((basis).constr ℂ (J.toLinearMap ∘ v)) (τ k⁻¹ *ᵥ x)) ∂ν
  rw [← J.integral_comp_comm (integrable_conjugate κ hκ τ hτ T x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by rw [← hT]; exact hJ k _)

end Average

omit [CompleteSpace E] in
private theorem compactFinite_mem_range_of_lifts (κ : Representation ℂ K V)
    (π : K →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)
    (j : V →ₗ[ℂ] E) (hj : ∀ k x, j (κ k x) = π k (j x))
    (hlift : ∀ {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      Function.Surjective (compactIntertwinerMap κ π j hj τ))
    (x : E) (hx : FiniteVectors.IsFiniteVector (linearRepresentation π) x) :
    x ∈ LinearMap.range j := by
  let S := FiniteVectors.orbitSubrepresentation (linearRepresentation π) x
  have : FiniteDimensional ℂ S.toSubmodule := hx
  let d := Module.finrank ℂ S.toSubmodule
  let b : Module.Basis (Fin d) ℂ S.toSubmodule := Module.finBasis ℂ S.toSubmodule
  let τ := KFiniteDual.subMatrix S
  have hτ : Continuous τ := by
    refine continuous_matrix fun i l => ?_
    have hOrbit : Continuous (fun k : K => S.toRepresentation k (b l)) :=
      (Continuous.comp hπ (continuous_id.prodMk (continuous_const (y := (b l : E))))).subtype_mk _
    have h : Continuous (fun k : K => b.coord i (S.toRepresentation k (b l))) :=
      (b.coord i).continuous_of_finiteDimensional.comp hOrbit
    simpa only [τ, KFiniteDual.subMatrix_apply, ← Module.Basis.coord_apply, b] using h
  let T : gkIntertwiners (linearRepresentation π) d τ :=
    ⟨S.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap, fun k v => by
      have h := KFiniteDual.subMatrix_mulVec S k (b.equivFun.symm v)
      change τ k *ᵥ (b.equivFun (b.equivFun.symm v)) =
        b.equivFun (S.toRepresentation k (b.equivFun.symm v)) at h
      rw [LinearEquiv.apply_symm_apply] at h
      change (b.equivFun.symm (τ k *ᵥ v) : E) = π k (b.equivFun.symm v : E)
      rw [h, LinearEquiv.symm_apply_apply]
      rfl⟩
  obtain ⟨L, hL⟩ := hlift τ hτ T
  let y : S.toSubmodule := ⟨x, FiniteVectors.self_mem_orbitSpan (linearRepresentation π) x⟩
  refine ⟨L.val (b.equivFun y), ?_⟩
  have h := congrArg (fun M : gkIntertwiners (linearRepresentation π) d τ =>
    M.val (b.equivFun y)) hL
  change j (L.val (b.equivFun y)) = (b.equivFun.symm (b.equivFun y) : E) at h
  rwa [LinearEquiv.symm_apply_apply] at h

section Recovery

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K]
  (κ : Representation ℂ K V) (π : K →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (hj : ∀ k x, j (κ k x) = π k (j x)) (hinj : Function.Injective j) (hd : DenseRange j)
  (hfin : ∀ x, FiniteVectors.IsFiniteVector κ x) (hadm : IsAdmissibleGKModule κ)
  (hπ : IsContinuousRepresentation π) (hnorm : ∀ k x, ‖π k x‖ = ‖x‖)

include hj hinj hd hfin hadm hπ hnorm

private theorem compactCompletion_admissible :
    IsAdmissibleGKModule (linearRepresentation π) := by
  intro d τ hτ
  have : FiniteDimensional ℂ (gkIntertwiners κ d τ) := hadm d τ hτ
  exact Module.Finite.of_surjective (compactIntertwinerMap κ π j hj τ)
    (compactIntertwinerMap_bijective π hπ τ hτ κ j hj hinj hd hfin hadm hnorm).2

private theorem compactCompletion_recover (x : E)
    (hx : FiniteVectors.IsFiniteVector (linearRepresentation π) x) :
    x ∈ LinearMap.range j :=
  compactFinite_mem_range_of_lifts κ π hπ j hj
    (fun τ hτ => (compactIntertwinerMap_bijective π hπ τ hτ κ j hj hinj hd hfin hadm hnorm).2) x hx

end Recovery

/-- A dense continuous equivariant injection from an admissible Banach
representation of a compact group identifies the two compact-finite parts. -/
def compactFiniteEquiv_of_dense
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (κ : K →* (U →L[ℂ] U)) (π : K →* (E →L[ℂ] E))
    (hκ : IsContinuousRepresentation κ) (hπ : IsContinuousRepresentation π)
    (J : U →L[ℂ] E) (hJ : ∀ k x, J (κ k x) = π k (J x))
    (hinj : Function.Injective J) (hd : DenseRange J)
    (hadm : IsAdmissibleGKModule (linearRepresentation κ)) :
    (FiniteVectors.representation (linearRepresentation κ)).Equiv
      (FiniteVectors.representation (linearRepresentation π)) := by
  let T : (linearRepresentation κ).IntertwiningMap (linearRepresentation π) :=
    ⟨J.toLinearMap, fun k => LinearMap.ext (hJ k)⟩
  refine (FiniteVectors.map T).ofBijective ⟨fun x y h =>
    Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := compactFinite_mem_range_of_lifts _ π hπ J.toLinearMap hJ
    (fun τ hτ => compactIntertwinerMap_surjective_of_dense π hπ τ hτ κ hκ J hJ hd hadm)
    x.val x.property
  have hfin : FiniteVectors.IsFiniteVector (linearRepresentation κ) y :=
    (FiniteVectors.isFiniteVector_map_iff T hinj y).mp (hy ▸ x.property)
  exact ⟨⟨y, hfin⟩, Subtype.ext hy⟩

/-- A continuous isometric completion of a compact-finite admissible carrier is
admissible, and its compact-finite vectors are exactly the original image. -/
def CompactHilbertAdmissibilityStatement : Prop :=
  ∀ {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (κ : Representation ℂ K V) (π : K →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E),
    (∀ k x, j (κ k x) = π k (j x)) → Function.Injective j → DenseRange j →
    (∀ x, FiniteVectors.IsFiniteVector κ x) → IsAdmissibleGKModule κ →
    IsContinuousRepresentation π → (∀ k x, ‖π k x‖ = ‖x‖) →
    IsAdmissibleGKModule (linearRepresentation π) ∧
    ∀ x, x ∈ LinearMap.range j ↔ FiniteVectors.IsFiniteVector (linearRepresentation π) x

theorem compactHilbertAdmissibility : CompactHilbertAdmissibilityStatement.{uK, uV, uE} := by
  intro K _ _ _ _ _ _ _ E _ _ _ V _ _ κ π j hj hinj hd hfin hadm hπ hnorm
  refine ⟨compactCompletion_admissible κ π j hj hinj hd hfin hadm hπ hnorm, fun x => ?_⟩
  refine ⟨?_, compactCompletion_recover κ π j hj hinj hd hfin hadm hπ hnorm x⟩
  rintro ⟨v, rfl⟩
  let J : κ.IntertwiningMap (linearRepresentation π) :=
    ⟨j, fun k => LinearMap.ext (hj k)⟩
  exact (hfin v).map J

end Langlands.Archimedean
