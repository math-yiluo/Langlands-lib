import Langlands.Endoscopy.Tempered.CycleNormalizationStatement
import Langlands.Endoscopy.Tempered.CycleExtensionProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # Whittaker normalization on a cycle of general linear blocks

This file proves `Langlands.Endoscopy.Tempered.CycleNormalizationStatement`. The
extension is the one of `Langlands.Endoscopy.Tempered.cycleExtension` in the product
coordinates, transported to `π` through the group isomorphism and the equivalence of
representations. A Whittaker functional of `π`, read on pure tensors in the product
coordinates, is its value at a constant tensor times the product of the values of the
single-block functional.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange Whittaker
open scoped TensorProduct

universe l e g v x

/-- Equal measures give equal twisted distributions; the measure-class instances
are propositions. -/
private theorem twistedDistribution_congr_measure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {μ ν : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant] (h : μ = ν)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V) :
    twistedDistribution μ ρ hρ A = twistedDistribution ν ρ hρ A := by
  subst h
  rfl

/-- If every slice of a functional on a finite tensor power is the multiple of `ω`
given by its value at `w`, where `ω w = 1`, then on pure tensors the functional is
its value at the constant tensor `w` times the product of the `ω`-values. -/
private theorem dual_tprod_eq_mul_prod {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Module.Dual ℂ (⨂[ℂ] _ : ι, V)) (ω : Module.Dual ℂ V) (w : V)
    (hslice : ∀ (y : ι → V) (i : ι) (z : V),
      Ω (⨂ₜ[ℂ] j, Function.update y i z j) = Ω (⨂ₜ[ℂ] j, Function.update y i w j) * ω z)
    (y : ι → V) :
    Ω (⨂ₜ[ℂ] i, y i) = Ω (⨂ₜ[ℂ] _ : ι, w) * ∏ i, ω (y i) := by
  -- Replace the inputs outside a growing set `s` by `w`.
  have key : ∀ s : Finset ι, Ω (⨂ₜ[ℂ] i, if i ∈ s then y i else w) =
      Ω (⨂ₜ[ℂ] _ : ι, w) * ∏ i ∈ s, ω (y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : (fun i => if i ∈ insert j s then y i else w) =
          Function.update (fun i => if i ∈ s then y i else w) j (y j) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · simp [Finset.mem_insert, hi]
      have h2 : Function.update (fun i => if i ∈ s then y i else w) j w =
          (fun i => if i ∈ s then y i else w) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [hj]
        · simp [Function.update_of_ne hi]
      rw [h1, hslice, h2, ih, Finset.prod_insert hj]
      ring
  simpa using key Finset.univ

/-- Proof of `CycleNormalizationStatement`: transport the cycle extension of the
product coordinates to `π`, and compute each Whittaker functional on pure tensors. -/
theorem cycleNormalization : CycleNormalizationStatement.{l, e, g, v, x} := by
  classical
  intro F _ E _ _ _ _ _ σ hσ n m t H _ _ _ _ _ _ _ _ ν _ η N ψ X _ _ π ha Match hcyc
  obtain ⟨_, _, _, _, _, μ, _, α, V, _, _, ρ, hρ, T, U, χ, ω, axis, Single,
    hμ, hη, ⟨eπ⟩, haxis, hψ, hω0, hωspan, -, hωT, hSingle, hSingleVal, hMatch⟩ := hcyc
  -- The automorphism `η` in product coordinates.
  let ηp : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E) :=
    (α.toMulEquiv.symm.trans η).trans α.toMulEquiv
  have hηp_apply : ∀ g, ηp g = α (η (α.symm g)) := fun g => rfl
  have hηp : ∀ g i, ηp g i = if i = Fin.last m then
      cycleTwist σ hσ n t (g (finRotate (m + 1) i)) else g (finRotate (m + 1) i) := by
    intro g i
    rw [hηp_apply, hη, α.apply_symm_apply]
  have hηα : ∀ h, ηp (α h) = α (η h) := by
    intro h
    rw [hηp_apply, α.symm_apply_apply]
  obtain ⟨A', hA', -, -, hmatch'⟩ :=
    cycleExtension μ ρ hρ (cycleTwist σ hσ n t) T m ηp hηp
  let P := FiniteTensor.external (fun _ : Fin (m + 1) => ρ)
  -- Transport the extension back to `π` through `eπ`.
  have hint : ∀ (h : H) (y : X),
      eπ.symm (A' (eπ (π h y))) = π (η h) (eπ.symm (A' (eπ y))) := by
    intro h y
    have h1 : eπ (π h y) = P (α h) (eπ y) :=
      Representation.IntertwiningMap.isIntertwining _ _ eπ.toIntertwiningMap h y
    have h2 : A' (P (α h) (eπ y)) = P (ηp (α h)) (A' (eπ y)) :=
      Representation.IntertwiningMap.isIntertwining _ _ A'.toIntertwiningMap (α h) (eπ y)
    have h3 : eπ.symm (P (α (η h)) (A' (eπ y))) = π (η h) (eπ.symm (A' (eπ y))) :=
      Representation.IntertwiningMap.isIntertwining _ _ eπ.symm.toIntertwiningMap (η h)
        (A' (eπ y))
    rw [h1, h2, hηα]
    exact h3
  let A : Extension η π :=
    Representation.Equiv.mk
      (eπ.toLinearEquiv.trans (A'.toLinearEquiv.trans eπ.toLinearEquiv.symm))
      (fun h => LinearMap.ext fun y => hint h y)
  have hAapp : ∀ y, A y = eπ.symm (A' (eπ y)) := fun y => rfl
  have hP : IsAdmissible P := FiniteTensor.isAdmissible_external (fun _ => ρ) (fun _ => hρ)
  have hPα : IsAdmissible (P.comp α.toMonoidHom) := isAdmissible_comp_continuousMulEquiv P α hP
  have hconj : eπ.toLinearEquiv.conj A.toLinearMap = A'.toLinearMap := by
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.conj_apply_apply]
    change eπ (eπ.symm (A' (eπ (eπ.symm w)))) = A' w
    rw [eπ.apply_symm_apply, eπ.apply_symm_apply]
  obtain ⟨htotal, hvalue⟩ := hmatch' Single hSingle hSingleVal
  refine ⟨fun f => ?_, A, ?_, ?_⟩
  · -- Totality, through the product coordinates.
    obtain ⟨z, hz⟩ := htotal (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
    exact ⟨z, (hMatch f z).2 hz⟩
  · -- The values, by transport along `eπ`, `α` and the product measure.
    intro f z hfz
    have h1 : twistedDistribution ν π ha A.toLinearMap f =
        twistedDistribution ν (P.comp α.toMonoidHom) hPα A'.toLinearMap f := by
      rw [← hconj]
      exact (LinearMap.congr_fun
        (twistedDistribution_eq_of_equivalent ν ha hPα eπ A.toLinearMap) f).symm
    let _ := α.isHaarMeasure_map ν
    have h2 : twistedDistribution ν (P.comp α.toMonoidHom) hPα A'.toLinearMap f =
        twistedDistribution (ν.map α) P hP A'.toLinearMap
          (Hecke.TestFunction.pullback α.symm.toHomeomorph f) :=
      twistedDistribution_comp_equiv α ν P hP hPα A'.toLinearMap f
    have h3 := LinearMap.congr_fun
      (twistedDistribution_congr_measure hμ P hP A'.toLinearMap)
      (Hecke.TestFunction.pullback α.symm.toHomeomorph f)
    rw [h1, h2, h3]
    exact hvalue _ _ ((hMatch f z).1 hfz)
  · -- Whittaker functionals: the product formula on pure tensors.
    intro Ω
    -- A vector on which `ω` is one.
    obtain ⟨w, hw⟩ : ∃ w : V, ω.val w = 1 := by
      by_contra hne
      push Not at hne
      apply hω0
      have hzero : ∀ y : V, ω.val y = 0 := by
        intro y
        by_contra hy
        apply hne ((ω.val y)⁻¹ • y)
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
      exact Subtype.ext (LinearMap.ext hzero)
    -- The functional in product coordinates.
    let Ω' : Module.Dual ℂ (⨂[ℂ] _ : Fin (m + 1), V) := Ω.val.comp eπ.toLinearEquiv.symm.toLinearMap
    have hΩ'app : ∀ y, Ω' y = Ω.val (eπ.symm y) := fun y => rfl
    -- Each slice of `Ω'` is a Whittaker functional of `ρ`, hence a multiple of `ω`.
    have hslice : ∀ (y : Fin (m + 1) → V) (i : Fin (m + 1)) (z : V),
        Ω' (⨂ₜ[ℂ] j, Function.update y i z j) =
          Ω' (⨂ₜ[ℂ] j, Function.update y i w j) * ω.val z := by
      intro y i z
      let ℓ : Module.Dual ℂ V := Ω'.comp ((PiTensorProduct.tprod ℂ).toLinearMap y i)
      have hℓapp : ∀ z, ℓ z = Ω' (⨂ₜ[ℂ] j, Function.update y i z j) := fun z => rfl
      have hℓ : ℓ ∈ functionals U χ ρ := by
        intro u z
        have hfun : (fun j => ρ ((Pi.mulSingle i (u : GeneralLinear n E) :
            Fin (m + 1) → GeneralLinear n E) j) (Function.update y i z j)) =
            Function.update y i (ρ (u : GeneralLinear n E) z) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp
          · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
        have htens : (⨂ₜ[ℂ] j, Function.update y i (ρ (u : GeneralLinear n E) z) j) =
            P (α (axis i u)) (⨂ₜ[ℂ] j, Function.update y i z j) := by
          rw [haxis, FiniteTensor.external_tprod, hfun]
        rw [hℓapp, hℓapp, htens, hΩ'app, hΩ'app]
        have h1 : eπ.symm (P (α (axis i u)) (⨂ₜ[ℂ] j, Function.update y i z j)) =
            π (axis i u) (eπ.symm (⨂ₜ[ℂ] j, Function.update y i z j)) :=
          Representation.IntertwiningMap.isIntertwining _ _ eπ.symm.toIntertwiningMap
            (axis i u) _
        rw [h1, Ω.property (axis i u), hψ]
      obtain ⟨c, hc⟩ := hωspan ⟨ℓ, hℓ⟩
      have hcz : ∀ z, ℓ z = c * ω.val z := by
        intro z
        have hz := congrArg (fun m' : functionals U χ ρ => m'.val z) hc
        simpa only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul] using hz
      rw [← hℓapp, ← hℓapp, hcz, hcz w, hw, mul_one]
    obtain ⟨c, hprod⟩ : ∃ c : ℂ, ∀ y : Fin (m + 1) → V,
        Ω' (⨂ₜ[ℂ] i, y i) = c * ∏ i, ω.val (y i) :=
      ⟨_, dual_tprod_eq_mul_prod Ω' ω.val w hslice⟩
    have hfix : Ω'.comp A'.toLinearMap = Ω' := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro y
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
      change Ω' (A' (⨂ₜ[ℂ] i, y i)) = Ω' (⨂ₜ[ℂ] i, y i)
      rw [hA', hprod, hprod]
      congr 1
      calc
        (∏ i, ω.val (if i = Fin.last m then T (y (finRotate (m + 1) i))
            else y (finRotate (m + 1) i))) = ∏ i, ω.val (y (finRotate (m + 1) i)) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : i = Fin.last m
          · simp only [h, ↓reduceIte]
            exact LinearMap.congr_fun hωT _
          · simp only [h, ↓reduceIte]
        _ = ∏ i, ω.val (y i) := Equiv.prod_comp (finRotate (m + 1)) (fun i => ω.val (y i))
    apply LinearMap.ext
    intro y
    change Ω.val (A y) = Ω.val y
    rw [hAapp]
    have := LinearMap.congr_fun hfix (eπ y)
    rw [LinearMap.comp_apply, hΩ'app, hΩ'app, eπ.symm_apply_apply] at this
    exact this

end Langlands.Endoscopy.Tempered
