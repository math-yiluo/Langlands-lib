import Langlands.Endoscopy.Tempered.CycleExtensionStatement

/-! # The twisted trace of a rotated cycle with a twist on the last output

This file proves `Langlands.Endoscopy.Tempered.CycleExtensionStatement`. The
extension is the forward cyclic reindexing of the tensor factors followed by
`T` on the last factor. Its twisted trace on a product test is computed as in
`Langlands.BaseChange.cyclicExternalTensorTrace`, with the last integrated
operator replaced by its composite on the right with `T`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped TensorProduct

universe u v

/-- The integrated action of an ordered convolution is the ordered product of
the integrated actions of its factors. -/
private theorem integratedAction_convolutionProduct {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    {m : ℕ} (ψ : Fin (m + 1) → SchwartzBruhat G) :
    Hecke.integratedAction μ ρ hρ (convolutionProduct μ ψ) =
      (List.ofFn fun i => Hecke.integratedAction μ ρ hρ (ψ i)).prod := by
  induction m with
  | zero =>
    simp [convolutionProduct_zero, List.ofFn_succ]
  | succ m ih =>
    rw [convolutionProduct_succ, List.ofFn_succ, List.prod_cons]
    ext v
    rw [Hecke.integratedAction_convolution, ih]
    rfl

/-- If `E i = 1` for every index before the last, then multiplying each factor
of the ordered product on the right by `E i` multiplies the whole product on the
right by `E (Fin.last m)`. -/
private theorem list_ofFn_prod_mul_last {V : Type v} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (t E : Fin (m + 1) → Module.End ℂ V)
    (hE : ∀ i : Fin m, E i.castSucc = 1) :
    (List.ofFn fun i => t i * E i).prod = (List.ofFn t).prod * E (Fin.last m) := by
  rw [List.ofFn_succ', List.ofFn_succ']
  simp only [hE, mul_one, List.concat_eq_append, List.prod_append, List.prod_singleton,
    mul_assoc]

/-- Proof of `CycleExtensionStatement`: rotate, twist the last output, and
compute the cyclic trace through a common finite-dimensional space of fixed vectors. -/
theorem cycleExtension : CycleExtensionStatement.{u, v} := by
  classical
  intro G _ _ _ _ _ _ _ _ _ μ _ V _ _ ρ hρ θ T m η hη π hπ ν
  -- The forward rotation of the tensor factors.
  let S := PiTensorProduct.reindex ℂ (fun _ : Fin (m + 1) => V) (finRotate (m + 1)).symm
  -- The twist: `T` on the last factor, the identity elsewhere.
  let E : Fin (m + 1) → V ≃ₗ[ℂ] V := fun i =>
    if i = Fin.last m then T.toLinearEquiv else LinearEquiv.refl ℂ V
  let e : (⨂[ℂ] _ : Fin (m + 1), V) ≃ₗ[ℂ] ⨂[ℂ] _ : Fin (m + 1), V :=
    S.trans (PiTensorProduct.congr E)
  have hS (x : Fin (m + 1) → V) :
      S (⨂ₜ[ℂ] i, x i) = ⨂ₜ[ℂ] i, x (finRotate (m + 1) i) := by
    simp [S, PiTensorProduct.reindex_tprod]
  have he (x : Fin (m + 1) → V) : e (⨂ₜ[ℂ] i, x i) =
      ⨂ₜ[ℂ] i, if i = Fin.last m then T (x (finRotate (m + 1) i))
                else x (finRotate (m + 1) i) := by
    rw [LinearEquiv.trans_apply, hS, PiTensorProduct.congr_tprod]
    congr 1
    funext i
    by_cases h : i = Fin.last m
    · simp only [E, h, ↓reduceIte]
      rfl
    · simp only [E, h, ↓reduceIte]
      rfl
  have hint (g : Fin (m + 1) → G) :
      e.toLinearMap ∘ₗ π g = (π.comp η.toMonoidHom) g ∘ₗ e.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
    change e (FiniteTensor.external (fun _ : Fin (m + 1) => ρ) g (⨂ₜ[ℂ] i, x i)) =
      FiniteTensor.external (fun _ : Fin (m + 1) => ρ) (η g) (e (⨂ₜ[ℂ] i, x i))
    rw [FiniteTensor.external_tprod, he, he, FiniteTensor.external_tprod]
    congr 1
    funext i
    rw [hη]
    by_cases h : i = Fin.last m
    · simp only [h, ↓reduceIte]
      exact LinearMap.congr_fun (T.toIntertwiningMap.isIntertwining' _) _
    · simp only [h, ↓reduceIte]
  let A : Extension η π := Representation.Equiv.mk e hint
  have hA (x : Fin (m + 1) → V) : A (⨂ₜ[ℂ] i, x i) =
      ⨂ₜ[ℂ] i, if i = Fin.last m then T (x (finRotate (m + 1) i))
                else x (finRotate (m + 1) i) :=
    he x
  have hAlin : A.toLinearMap =
      (PiTensorProduct.map fun i => (E i).toLinearMap).comp S.toLinearMap := rfl
  -- The trace identity on a pure product test.
  have htrace (ψ : Fin (m + 1) → SchwartzBruhat G) :
      twistedDistribution ν π hπ A.toLinearMap (SchwartzBruhat.piTensor ψ) =
        twistedDistribution μ ρ hρ T.toLinearMap (convolutionProduct μ ψ) := by
    let t (i : Fin (m + 1)) := Hecke.integratedAction μ ρ hρ.1 (ψ i)
    let D (i : Fin (m + 1)) : Module.End ℂ V := (E i).toLinearMap
    have hDlast : D (Fin.last m) = T.toLinearMap := by
      simp only [D, E, ↓reduceIte]
    have hDcast (i : Fin m) : D i.castSucc = 1 := by
      simp only [D, E, Fin.castSucc_ne_last, ↓reduceIte]
      rfl
    let t' (i : Fin (m + 1)) : Module.End ℂ V := t i * D i
    obtain ⟨K, _, _, hK, hrange⟩ := Hecke.exists_common_finiteDimensional_fixedVectors
      μ ρ hρ (Finset.univ.image ψ) ⊤
    let W := fixedVectors ρ K.toSubgroup
    have : FiniteDimensional ℂ W := hK
    let g : W →ₗ[ℂ] V := W.subtype
    have ht (i : Fin (m + 1)) : (t i).range ≤ W :=
      hrange (ψ i) (Finset.mem_image_of_mem ψ (Finset.mem_univ i))
    have ht' (i : Fin (m + 1)) : (t' i).range ≤ W :=
      (LinearMap.range_comp_le_range _ _).trans (ht i)
    let f (i : Fin (m + 1)) : V →ₗ[ℂ] W :=
      (t' i).codRestrict W (fun x => ht' i (LinearMap.mem_range_self _ x))
    let q (i : Fin (m + 1)) : Module.End ℂ W := (f i).comp g
    have hcomm (L : List (Fin (m + 1))) :
        (L.map t').prod.comp g = g.comp (L.map q).prod := by
      induction L with
      | nil =>
        change LinearMap.id.comp g = g.comp LinearMap.id
        simp
      | cons i L ih =>
        simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, LinearMap.comp_assoc,
          ih]
        rfl
    have hprod : (List.ofFn t').prod.comp g = g.comp (List.ofFn q).prod := by
      simpa only [List.map_ofFn, Function.comp_id] using hcomm (List.ofFn id)
    -- The single-factor side.
    let C := Character.finiteRankIntegratedAction μ ρ hρ (convolutionProduct μ ψ)
    have hC : C.val = (List.ofFn t).prod := integratedAction_convolutionProduct μ ρ hρ.1 ψ
    let CT : finiteRankEnd V := ⟨C.val.comp T.toLinearMap, C.property.comp_right _⟩
    have hCT : CT.val = (List.ofFn t').prod := by
      change C.val.comp T.toLinearMap = _
      rw [hC, list_ofFn_prod_mul_last t D hDcast, hDlast, Module.End.mul_eq_comp]
    have hhead : (List.ofFn t').prod = t' 0 * (List.ofFn (Fin.tail t')).prod := by
      simp only [Fin.tail_def, List.ofFn_succ, List.prod_cons]
    have hCTW : CT.val.range ≤ W := by
      rw [hCT, hhead, Module.End.mul_eq_comp]
      exact (LinearMap.range_comp_le_range _ _).trans (ht' 0)
    have hlower : twistedDistribution μ ρ hρ T.toLinearMap (convolutionProduct μ ψ) =
        LinearMap.trace ℂ W (List.ofFn q).prod := by
      rw [twistedDistribution_apply]
      change FiniteRankEnd.trace CT = _
      rw [FiniteRankEnd.trace_eq_subspace CT W hCTW]
      congr 1
      ext x
      change CT.val (g x) = g ((List.ofFn q).prod x)
      rw [hCT]
      exact LinearMap.congr_fun hprod x
    -- The cycle side.
    let Φ := SchwartzBruhat.piTensor ψ
    have hupper : Hecke.integratedAction ν π hπ.1 Φ = PiTensorProduct.map t := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro w
      simpa only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod] using
        integratedAction_external_tprod (fun _ : Fin (m + 1) => μ) (fun _ => ρ)
          (fun _ => hρ.1) ψ w
    rw [hlower, twistedDistribution_apply]
    have hfactor :
        (⟨(Character.finiteRankIntegratedAction ν π hπ Φ).val.comp A.toLinearMap,
          (Character.finiteRankIntegratedAction ν π hπ Φ).property.comp_right A.toLinearMap⟩ :
          finiteRankEnd (⨂[ℂ] _ : Fin (m + 1), V)) =
          FiniteRankEnd.ofFactorization ((PiTensorProduct.map f).comp S.toLinearMap)
            (PiTensorProduct.map fun _ => g) := by
      apply Subtype.ext
      change (Hecke.integratedAction ν π hπ.1 Φ).comp A.toLinearMap =
        (PiTensorProduct.map fun _ => g).comp ((PiTensorProduct.map f).comp S.toLinearMap)
      rw [hupper, hAlin, ← LinearMap.comp_assoc, ← PiTensorProduct.map_comp,
        ← LinearMap.comp_assoc, ← PiTensorProduct.map_comp]
      rfl
    rw [hfactor]
    exact FiniteRankEnd.trace_factorized_cyclicTensor f g
  refine ⟨A, hA, ?_, htrace, ?_⟩
  · -- A product of copies of a `T`-fixed functional is fixed by `A`.
    intro ω Ω hΩ hω
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    change Ω (A (⨂ₜ[ℂ] i, x i)) = Ω (⨂ₜ[ℂ] i, x i)
    rw [hA, hΩ, hΩ]
    calc
      (∏ i, ω (if i = Fin.last m then T (x (finRotate (m + 1) i))
          else x (finRotate (m + 1) i))) = ∏ i, ω (x (finRotate (m + 1) i)) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h : i = Fin.last m
        · simp only [h, ↓reduceIte]
          exact LinearMap.congr_fun hω _
        · simp only [h, ↓reduceIte]
      _ = ∏ i, ω (x i) := Equiv.prod_comp (finRotate (m + 1)) (fun i => ω (x i))
  · intro Match hMatch hvalue
    let P : Set (SchwartzBruhat (Fin (m + 1) → G) × ℂ) :=
      {p | ∃ ψ : Fin (m + 1) → SchwartzBruhat G,
        p.1 = SchwartzBruhat.piTensor ψ ∧ Match (convolutionProduct μ ψ) p.2}
    constructor
    · -- Totality: the first projection of the span of `P` is everything.
      intro F
      have hP : LinearMap.fst ℂ (SchwartzBruhat (Fin (m + 1) → G)) ℂ '' P =
          Set.range (SchwartzBruhat.piTensor (X := fun _ : Fin (m + 1) => G)) := by
        ext h
        constructor
        · rintro ⟨p, ⟨ψ, hψ, _⟩, rfl⟩
          exact ⟨ψ, hψ.symm⟩
        · rintro ⟨ψ, rfl⟩
          obtain ⟨z, hz⟩ := hMatch (convolutionProduct μ ψ)
          exact ⟨(SchwartzBruhat.piTensor ψ, z), ⟨ψ, rfl, hz⟩, rfl⟩
      have hF : F ∈ (Submodule.span ℂ P).map
          (LinearMap.fst ℂ (SchwartzBruhat (Fin (m + 1) → G)) ℂ) := by
        rw [Submodule.map_span, hP, SchwartzBruhat.span_piTensor]
        exact Submodule.mem_top
      obtain ⟨p, hp, rfl⟩ := hF
      exact ⟨p.2, hp⟩
    · -- Values: the relation `Θ p.1 = p.2` is linear and holds on `P`.
      intro F z hFz
      let L : (SchwartzBruhat (Fin (m + 1) → G) × ℂ) →ₗ[ℂ] ℂ :=
        (twistedDistribution ν π hπ A.toLinearMap).comp
            (LinearMap.fst ℂ (SchwartzBruhat (Fin (m + 1) → G)) ℂ) -
          LinearMap.snd ℂ (SchwartzBruhat (Fin (m + 1) → G)) ℂ
      have hle : Submodule.span ℂ P ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro p ⟨ψ, hψ, hm⟩
        change twistedDistribution ν π hπ A.toLinearMap p.1 - p.2 = 0
        rw [hψ, htrace, hvalue _ _ hm, sub_self]
      have h0 := hle hFz
      rw [LinearMap.mem_ker] at h0
      change twistedDistribution ν π hπ A.toLinearMap F - z = 0 at h0
      exact sub_eq_zero.mp h0

end Langlands.Endoscopy.Tempered
