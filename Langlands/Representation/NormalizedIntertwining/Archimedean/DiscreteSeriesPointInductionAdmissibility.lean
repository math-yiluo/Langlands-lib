import Langlands.Representation.Archimedean.AdmissibleProductTensor
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.Archimedean.UnitaryCompactAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs

/-!
# Admissibility and grouped compact slices

An intertwiner from a finite compact type into a normalized induction is
determined by its slice at the compact identity. Admissibility of the inducing
blocks bounds all partial functions of these slices in finite-dimensional
spaces. This proves admissibility of the induction and of the inner inductions
used to group compact slices.
-/

noncomputable section

open scoped Matrix

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open Langlands.Global.ArchimedeanCompactBlocks

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private def blockCompactMatrix (i : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix.unitaryGroup (Fin N) F :=
  (unitaryCompactMatrix F N).comp ((compactLeviEmbedding F B).comp
    ((MonoidHom.mulSingle (fun j => unitaryCompact F (B.size j)) i).comp
      (matrixUnitaryToCompact F (B.size i))))

private theorem continuous_blockCompactMatrix (i : Fin B.length) :
    Continuous (blockCompactMatrix (F := F) i) := by
  have hLevi : Continuous (compactLeviEmbedding F B) := by
    change Continuous fun q : ∀ j, unitaryCompact F (B.size j) =>
      (⟨B.leviEmbedding F (fun j => (q j).val), (compactLeviEmbedding F B q).property⟩ :
        unitaryCompact F N)
    exact (continuous_leviEmbedding_unitaryCompact B).subtype_mk _
  exact (continuous_unitaryCompactMatrix F N).comp (hLevi.comp
    ((continuous_mulSingle (A := fun j => unitaryCompact F (B.size j)) i).comp
      (continuous_matrixUnitaryToCompact F (B.size i))))

private theorem blockCompactMatrix_toUnits (i : Fin B.length)
    (q : Matrix.unitaryGroup (Fin (B.size i)) F) :
    Unitary.toUnits (blockCompactMatrix i q) =
      B.leviEmbedding F (Pi.mulSingle i (Unitary.toUnits q)) := by
  rw [blockCompactMatrix, MonoidHom.comp_apply, toUnits_unitaryCompactMatrix,
    MonoidHom.comp_apply, compactLeviEmbedding_val]
  apply congrArg (B.leviEmbedding F)
  funext j
  by_cases hj : j = i
  · subst j
    simp [MonoidHom.mulSingle]
  · simp [MonoidHom.mulSingle, Pi.mulSingle_eq_of_ne hj]

private def identityPartial (π : Blocks F B) (s : Fin B.length → ℂ)
    (i : Fin B.length) (m : B.Levi F) : inducedKFinite π s →ₗ[ℂ] (π i).KFinite :=
  ((slicePartial s 1 i m).comp (inducedKFinite π s).subtype).codRestrict (π i).KFinite
    fun f => slice_partial_mem_KFinite f 1 i m

private theorem identityPartial_equivariant (π : Blocks F B) (s : Fin B.length → ℂ)
    (i : Fin B.length) (m : B.Levi F) (q : Matrix.unitaryGroup (Fin (B.size i)) F)
    (f : inducedKFinite π s) :
    identityPartial π s i m (inducedRep π s (blockCompactMatrix i q) f) =
      (π i).gkRep q (identityPartial π s i m f) := by
  apply Subtype.ext
  funext x
  change slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F)
      (Unitary.toUnits (blockCompactMatrix i q)) f.val) 1 (Function.update m i x) =
    slice B s f.val 1 (Function.update m i (x * Unitary.toUnits q))
  have hq : (Pi.mulSingle i (Unitary.toUnits q) : B.Levi F) ∈ leviCompact F B :=
    blockSingle_mem_leviCompact q.property
  rw [leviCompact, Subgroup.mem_pi] at hq
  rw [blockCompactMatrix_toUnits, PrincipalSeries.slice_rightTranslation_one,
    PrincipalSeries.update_mul_mulSingle, PrincipalSeries.slice_mul_unitary s f.val 1 _ _
      (fun j => hq j (Set.mem_univ j)), mul_one]

private theorem finiteDimensional_leviSpan
    (A : ∀ i, Submodule ℂ (GeneralLinear (B.size i) F → ℂ))
    [∀ i, FiniteDimensional ℂ (A i)] : FiniteDimensional ℂ (leviSpan A) := by
  classical
  let b (i : Fin B.length) := Module.finBasis ℂ (A i)
  let w (a : ∀ i, Fin (Module.finrank ℂ (A i))) : B.Levi F → ℂ :=
    prodFun fun i => (b i (a i)).val
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range w))
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  let c (i : Fin B.length) (j : Fin (Module.finrank ℂ (A i))) := (b i).repr (f i) j
  have hrepr (i) (m : GeneralLinear (B.size i) F) :
      (f i).val m = ∑ j, c i j * (b i j).val m := by
    have h := congrArg (fun y : A i => y.val m) ((b i).sum_repr (f i)).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  have hp : (prodFun fun i => (f i).val) =
      ∑ a : ∀ i, Fin (Module.finrank ℂ (A i)), (∏ i, c i (a i)) • w a := by
    funext m
    simp only [prodFun, hrepr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  rw [hp]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Normalized induction of admissible blocks is admissible. -/
theorem inducedAdmissibilityFor_of_partialEvaluations (F : Type) [RCLike F] : InducedAdmissibilityFor F := by
  classical
  intro N B π hπ s d τ hτ
  let : AddCommGroup (inducedKFinite π s) := (inducedKFinite π s).addCommGroup
  let H := gkIntertwiners (inducedRep π s) d τ
  let : AddCommGroup H := H.addCommGroup
  have bound (i : Fin B.length) : ∃ A : Submodule ℂ (GeneralLinear (B.size i) F → ℂ),
      FiniteDimensional ℂ A ∧ ∀ (T : H) (x : Fin d → ℂ) (m : B.Levi F),
        (identityPartial π s i m (T.val x)).val ∈ A := by
    let τi := τ.comp (blockCompactMatrix i)
    let L (z : H × B.Levi F) : gkIntertwiners (π i).gkRep d τi :=
      ⟨(identityPartial π s i z.2).comp z.1.val, by
        intro q x
        change identityPartial π s i z.2 (z.1.val (τ (blockCompactMatrix i q) *ᵥ x)) =
          (π i).gkRep q (identityPartial π s i z.2 (z.1.val x))
        rw [z.1.property (blockCompactMatrix i q) x, identityPartial_equivariant]⟩
    let A (j : Fin d) : Submodule ℂ (π i).KFinite :=
      Submodule.span ℂ (Set.range fun z : H × B.Levi F => (L z).val (Pi.single j 1))
    let (j : Fin d) : FiniteDimensional ℂ (A j) :=
      finiteDimensional_span_range_intertwiners (π i).gkRep (hπ i) d τi
        (hτ.comp (continuous_blockCompactMatrix i)) L (Pi.single j 1)
    refine ⟨(⨆ j, A j).map (π i).KFinite.subtype, inferInstance, ?_⟩
    intro T x m
    refine ⟨(L (T, m)).val x, ?_, rfl⟩
    rw [← Finset.univ_sum_single x, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [show Pi.single j (x j) = x j • (Pi.single j 1 : Fin d → ℂ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j
      (Submodule.subset_span ⟨(T, m), rfl⟩))
  choose A hfin hmem using bound
  let : ∀ i, FiniteDimensional ℂ (A i) := hfin
  let W := leviSpan A
  let : FiniteDimensional ℂ W := finiteDimensional_leviSpan A
  let ev : H →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] W) :=
    { toFun := fun T => ((PrincipalSeries.sliceOne s).comp
          ((inducedKFinite π s).subtype.comp T.val)).codRestrict W fun x =>
        mem_leviSpan_of_partial fun m i => hmem i T x m
      map_add' := by
        intro T U
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change PrincipalSeries.sliceOne s ((T.val x).val + (U.val x).val) =
          PrincipalSeries.sliceOne s (T.val x).val + PrincipalSeries.sliceOne s (U.val x).val
        exact map_add _ _ _
      map_smul' := by
        intro c T
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change PrincipalSeries.sliceOne s (c • (T.val x).val) =
          c • PrincipalSeries.sliceOne s (T.val x).val
        exact map_smul _ _ _ }
  have : FiniteDimensional ℂ ((Fin d → ℂ) →ₗ[ℂ] W) :=
    Module.Finite.equiv ((Pi.basisFun ℂ (Fin d)).constr ℂ :
      (Fin d → W) ≃ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] W))
  change FiniteDimensional ℂ H
  refine Module.Finite.of_injective ev ?_
  intro T U h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply compactRestriction_injective s
  funext k
  have he (V : H) : slice B s (V.val (τ (unitaryCompactMatrix F N k) *ᵥ x)).val 1 =
      compactRestriction (V.val x) k := by
    rw [V.property (unitaryCompactMatrix F N k) x]
    change slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F)
      (Unitary.toUnits (unitaryCompactMatrix F N k)) (V.val x).val) 1 = _
    rw [toUnits_unitaryCompactMatrix, PrincipalSeries.slice_rightTranslation_one]
    rfl
  rw [← he T, ← he U]
  exact congrArg Subtype.val (LinearMap.congr_fun h _)

/-- Compact slices group into inner induced factors when the inducing blocks of
each inner induction are admissible. -/
def GroupedAdmissibleCompactSlicesStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ i, Blocks F (S i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ)
    (_κ : ∀ i, CompactFactor F (B.size i)),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) →
    ∀ (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s))
      (k : unitaryCompact F N),
      slice B s f.val k.val ∈ leviSpan (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ)))

theorem groupedAdmissibleCompactSlices : GroupedAdmissibleCompactSlicesStatement := by
  intro F _ N B S δ s v κ hδ f k
  exact groupedCompactSlices F N B S δ s v κ
    (fun i => inducedAdmissibilityFor_of_partialEvaluations F (B.size i) (S i) (δ i) (hδ i) _) f k

end Langlands.NormalizedIntertwining.Archimedean
