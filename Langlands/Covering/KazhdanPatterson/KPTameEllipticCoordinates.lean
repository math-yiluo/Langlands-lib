import Langlands.Covering.KazhdanPatterson.KPIntegralTorsionCentralizerCharacter
import Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight
import Langlands.Algebra.IrreducibleCharpoly

/-! # Integral field coordinates for the torsion part of an elliptic matrix -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinearGroup (integralSubgroup)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open BaseChange ValuativeRel JacquetLanglands _root_.Matrix _root_.Polynomial

private theorem unique_coordinate {F : Type} [Field F] {r : ℕ} (hr : 0 < r)
    {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (hg : IsRegularElliptic g) (b : ∀ i, GeneralLinear (d i) (L i))
    (he : ∀ v i, e (g.val *ᵥ v) i = (b i).val *ᵥ e v i) : Nonempty (Unique ι) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  have hι : Nonempty ι := by
    by_contra! h
    exact one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))
  obtain ⟨i⟩ := hι
  let P : Module.End F (∀ k, Fin (d k) → L k) :=
    (LinearMap.single F (fun k => Fin (d k) → L k) i).comp (LinearMap.proj i)
  let ψ := Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv F)
  let M := ψ.symm P
  have hM (v : Fin r → F) : e (M *ᵥ v) = Pi.single i (e v i) := by
    have h : ψ M = P := ψ.apply_symm_apply _
    have ht := congrArg (fun z : Module.End F (∀ k, Fin (d k) → L k) => z (e v)) h
    change e (M *ᵥ e.symm (e v)) = Pi.single i (e v i) at ht
    rwa [e.symm_apply_apply] at ht
  have hc : g.val * M = M * g.val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    apply e.injective
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM]
    funext j
    rw [he, hM, he]
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  have hn : M ≠ 0 := by
    intro h
    have hh := congrFun (hM (e.symm 1)) i
    simp [h] at hh
  have hinj := Matrix.mulVec_injective_of_det_ne_zero
    (IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul _ _ _ hg.2 hc hn)
  refine ⟨⟨⟨i⟩, fun j => ?_⟩⟩
  change j = i
  by_contra h
  let v := e.symm (Pi.single j 1)
  have hv : v = 0 := by
    apply hinj
    apply e.injective
    rw [hM, mulVec_zero, map_zero]
    simp [v, Pi.single_eq_of_ne (Ne.symm h)]
  have hj := congrFun (e.apply_symm_apply (Pi.single j 1)) j
  change e v j = _ at hj
  simp [hv] at hj

open ClassFieldTheory.Local.KummerNorm

private theorem scalarPower_coordinate {F E : Type} [Field F] [Field E] [Algebra F E]
    {r d : ℕ} (hd : 0 < d) (e : (Fin r → F) ≃ₗ[F] (Fin d → E)) (s : GeneralLinear r F)
    (y : E) (he : ∀ v, e (s.val *ᵥ v) = y • e v)
    (n : ℕ) (x : Fˣ) (hs : s.val ^ n = algebraMap F _ x) : y ^ n = algebraMap F E x := by
  have hp (k : ℕ) (v : Fin r → F) : e ((s.val ^ k) *ᵥ v) = y ^ k • e v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, he, ih, pow_succ', mul_smul]
  have h := hp n (e.symm 1)
  rw [hs, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul,
    e.apply_symm_apply, ← IsScalarTower.algebraMap_smul E] at h
  simpa using congrFun h.symm ⟨0, hd⟩

/-- The integral torsion centralizer is a single restriction of scalars when it
contains a regular elliptic matrix. The scalar power identifies the extension. -/
def KPTameEllipticCoordinates (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  0 < r → (primitiveRoots n F).Nonempty → ∀ (g s : GeneralLinear r F),
    IsRegularElliptic g → g ∈ glCentralizer s →
    s ∈ integralSubgroup (Fin r) (valuation F).integer →
    ∀ (m : ℕ), valuation F (m : F) = 1 → s ^ m = 1 →
    ∀ x : Fˣ, s.val ^ n = algebraMap F _ x →
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (_ : TopologicalSpace E) (_ : ValuativeRel E) (_ : IsNonarchimedeanLocalField E)
      (_ : (valuation F).HasExtension (valuation E)) (d : ℕ) (_ : 0 < d) (y : E)
      (e : (Fin r → F) ≃ₗ[F] (Fin d → E)) (f : glCentralizer s ≃ₜ* GeneralLinear d E),
      r = d * Module.finrank F E ∧ Algebra.adjoin F {y} = ⊤ ∧ y ^ m = 1 ∧
      y ^ n = algebraMap F E x ∧ Nonempty (radicalField F n (x : F) ≃ₐ[F] E) ∧
      (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) ∧
      (∀ v, e (s.val *ᵥ v) = y • e v) ∧
      (∀ v, (∀ j, valuation F (v j) ≤ 1) ↔ ∀ j, valuation E (e v j) ≤ 1) ∧
      (∀ (b : glCentralizer s) v, e (b.val.val *ᵥ v) = (f b).val *ᵥ e v) ∧
      ∀ b : glCentralizer s, b.val ∈ integralSubgroup (Fin r) (valuation F).integer ↔
        f b ∈ integralSubgroup (Fin d) (valuation E).integer

set_option maxHeartbeats 800000 in
theorem kpTameEllipticCoordinates {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n] :
    KPTameEllipticCoordinates F r n := by
  classical
  intro hr hζ g s hg hgs hs m hm hsm x hsx
  obtain ⟨ι, _, L, _, _, _, _, _, _, _, d, hd, t, e, f, ht, htm, he, hl, hf, hint⟩ :=
    integralTorsionCentralizer (K := F) (r := r) s m hm hsm hs
  obtain ⟨hι⟩ := unique_coordinate hr hd e g hg (f ⟨g, hgs⟩) (hf ⟨g, hgs⟩)
  let i : ι := default
  let E := L i
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let e' := e.trans (LinearEquiv.piUnique F (fun j => Fin (d j) → L j))
  let H := fun j => GeneralLinear (d j) (L j)
  let f' := f.trans (ContinuousMulEquiv.mk (MulEquiv.piUnique H)
    (Homeomorph.piUnique H).continuous (Homeomorph.piUnique H).symm.continuous)
  have hy : Algebra.adjoin F {t i} = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨p, hp⟩ := ht (Pi.single i z)
    have h := congrFun hp i
    rw [aeval_pi_apply₂, Pi.single_eq_same] at h
    rw [← h]
    exact aeval_mem_adjoin_singleton F (t i)
  have hym : t i ^ m = 1 := congrFun htm i
  have hyn := scalarPower_coordinate (hd i) e' s (t i) (fun v => he v i) n x hsx
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, d i, hd i, t i, e', f', ?_, hy, hym, hyn, ?_,
    LocalField.torsionGeneratorUniformizer (K := F) (L := E) (t i) m hm hym hy,
    fun v => he v i, ?_, fun b v => hf b v i, ?_⟩
  · simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one] using e'.finrank_eq
  · let P := X ^ n - C (x : F)
    let : IsSplittingField F E P := by
      constructor
      · rw [show P = X ^ n - C (x : F) from rfl, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
        exact X_pow_sub_C_splits_of_isPrimitiveRoot
          (((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).map_of_injective
            (algebraMap F E).injective) hyn
      · apply top_unique
        rw [← hy]
        apply Algebra.adjoin_mono
        apply Set.singleton_subset_iff.mpr
        apply mem_rootSet.mpr
        exact ⟨X_pow_sub_C_ne_zero (NeZero.pos n) _, by
          rw [show P = X ^ n - C (x : F) from rfl, map_sub, map_pow, aeval_X, aeval_C, hyn, sub_self]⟩
    exact ⟨(IsSplittingField.algEquiv (radicalField F n (x : F)) P).trans
      (IsSplittingField.algEquiv E P).symm⟩
  · intro v
    rw [hl]
    refine ⟨fun h => h i, fun h j => ?_⟩
    rw [Subsingleton.elim j i]
    exact h
  · intro b
    rw [hint]
    refine ⟨fun h => h i, fun h j => ?_⟩
    rw [Subsingleton.elim j i]
    exact h

end Langlands.KazhdanPatterson
