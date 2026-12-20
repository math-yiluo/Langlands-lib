import Langlands.Endoscopy.Tempered.LeviNormalizationStatement
import Langlands.Endoscopy.Tempered.BlockExtensionProof
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open scoped TensorProduct

universe g b m j v x

section Slices

variable {ι : Type b} [Fintype ι] [DecidableEq ι]
  {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Change one entry at a time, placing the scalar in the residual entry. -/
private theorem fixed_of_slices (r : ι) (p : ℂ) (B : ∀ i, Module.End ℂ (V i))
    (Ω : Module.Dual ℂ (⨂[ℂ] i, V i))
    (hs : ∀ (y : ∀ i, V i) (i : ι),
      let ℓ := Ω.comp ((PiTensorProduct.tprod ℂ).toLinearMap y i)
      ℓ.comp ((if i = r then p else 1) • B i) = ℓ) :
    Ω.comp (p • PiTensorProduct.map B) = Ω := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  let c : ι → ℂ := fun i => if i = r then p else 1
  let z : ∀ i, V i := fun i => c i • B i (y i)
  have h : ∀ S : Finset ι, Ω (PiTensorProduct.tprod ℂ (S.piecewise z y)) =
      Ω (PiTensorProduct.tprod ℂ y) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i S hi ih =>
      rw [Finset.piecewise_insert, ← ih]
      have step := LinearMap.congr_fun (hs (S.piecewise z y) i) (y i)
      change Ω (PiTensorProduct.tprod ℂ (Function.update (S.piecewise z y) i (z i))) =
        Ω (PiTensorProduct.tprod ℂ (Function.update (S.piecewise z y) i (y i))) at step
      rwa [Function.update_eq_self_iff.mpr (S.piecewise_eq_of_notMem z y hi).symm] at step
  have hc : ∏ i, c i = p := Fintype.prod_ite_eq' r (fun _ => p)
  have hu := h Finset.univ
  rw [Finset.piecewise_univ] at hu
  dsimp only [z] at hu
  rw [MultilinearMap.map_smul_univ, hc] at hu
  change Ω ((p • PiTensorProduct.map B) (PiTensorProduct.tprod ℂ y)) = _
  rw [LinearMap.smul_apply, PiTensorProduct.map_tprod]
  exact hu

/-- Restricting a functional to each coordinate gives both reflection of genericity
and preservation of arbitrary Whittaker functionals under the paired operator. -/
private theorem whittaker_of_tensor {M : Type g} [Group M] {H : ι → Type m} [∀ i, Group (H i)]
    {X : Type x} [AddCommGroup X] [Module ℂ X] (α : M →* (∀ i, H i))
    (π : Representation ℂ M X) (ρ : ∀ i, Representation ℂ (H i) (V i))
    (e : π.Equiv ((FiniteTensor.external ρ).comp α))
    (r : ι) (p : ℂ) (A : Module.End ℂ X) (B : ∀ i, Module.End ℂ (V i))
    (hA : ∀ y, e (A y) = p • PiTensorProduct.map B (e y))
    (U : Subgroup M) (χ : U →* ℂˣ) (N : ∀ i, Subgroup (H i))
    (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U)
    (haxis : ∀ i h, α (axis i h) = Pi.mulSingle i (h : H i))
    (hχ : ∀ i h, χ (axis i h) = ψ i h) :
    (Nontrivial (functionals U χ π) → ∀ i, Nontrivial (functionals (N i) (ψ i) (ρ i))) ∧
    ((∀ i (ℓ : functionals (N i) (ψ i) (ρ i)),
        ℓ.val.comp ((if i = r then p else 1) • B i) = ℓ.val) →
      ∀ ω : functionals U χ π, ω.val.comp A = ω.val) := by
  let Ω (ω : functionals U χ π) : Module.Dual ℂ (⨂[ℂ] i, V i) := ω.val.comp e.symm.toLinearMap
  have he (ω : functionals U χ π) (y : X) : Ω ω (e y) = ω.val y := by
    change ω.val (e.symm (e y)) = _
    rw [e.symm_apply_apply]
  have hs (ω : functionals U χ π) (y : ∀ i, V i) (i : ι) :
      (Ω ω).comp ((PiTensorProduct.tprod ℂ).toLinearMap y i) ∈
        functionals (N i) (ψ i) (ρ i) := by
    intro h v
    let t := PiTensorProduct.tprod ℂ (Function.update y i v)
    have hint := LinearMap.congr_fun (e.symm.isIntertwining' (axis i h : M)) t
    change e.symm (FiniteTensor.external ρ (α (axis i h)) t) = π (axis i h) (e.symm t) at hint
    rw [haxis, FiniteTensor.external_mulSingle, FiniteTensor.map_slot_tprod_update] at hint
    change ω.val (e.symm (PiTensorProduct.tprod ℂ (Function.update y i (ρ i h v)))) =
      (ψ i h : ℂ) * ω.val (e.symm t)
    rw [hint, ω.property, hχ]
  constructor
  · intro hω i
    obtain ⟨ω, hne⟩ := exists_ne (0 : functionals U χ π)
    have hex : ∃ y : ∀ i, V i, Ω ω (PiTensorProduct.tprod ℂ y) ≠ 0 := by
      by_contra! h
      have hz : Ω ω = 0 := by
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        exact h
      apply hne
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      rw [← he ω y, hz]
      rfl
    obtain ⟨y, hy⟩ := hex
    let ℓ : functionals (N i) (ψ i) (ρ i) := ⟨_, hs ω y i⟩
    refine ⟨ℓ, 0, fun h => hy ?_⟩
    have hz := LinearMap.congr_fun (congrArg Subtype.val h) (y i)
    change Ω ω (PiTensorProduct.tprod ℂ (Function.update y i (y i))) = 0 at hz
    rwa [Function.update_eq_self] at hz
  · intro hfix ω
    have hΩ := fixed_of_slices r p B (Ω ω) fun y i => hfix i ⟨_, hs ω y i⟩
    apply LinearMap.ext
    intro y
    change ω.val (A y) = ω.val y
    rw [← he ω (A y), hA, ← he ω y]
    exact LinearMap.congr_fun hΩ (e y)

end Slices

/-- Transport the inverse pullback convention to a forward extension and transport
its twisted character with the same change of coordinates. -/
private theorem transport_extension {M : Type g} {H : Type m} [Group M] [Group H]
    [TopologicalSpace M] [TopologicalSpace H] [IsTopologicalGroup M] [IsTopologicalGroup H]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {X : Type x} [AddCommGroup X] [Module ℂ X] {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
    (α : M ≃ₜ* H) (δ : M ≃ₜ* M) (η : H ≃* H) (hδ : Function.Semiconj α δ η)
    (ν : Measure M) [ν.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure] (hμ : ν.map α = μ)
    (π : Representation ℂ M X) (σ : Representation ℂ H Y) (hπ : IsAdmissible π)
    (hσ : IsAdmissible σ) (e : π.Equiv (σ.comp α.toMonoidHom))
    (A : Representation.Equiv (π.comp δ.symm.toMonoidHom) π) :
    ∃ C : Extension η σ, (∀ y, C (e y) = e (A y)) ∧
      ∀ f, twistedDistribution μ σ hσ C.toLinearMap f =
        twistedDistribution ν π hπ A.toLinearMap (Hecke.TestFunction.pullback α.toHomeomorph f) := by
  let C : Extension η σ := Representation.Equiv.mk
    ((e.toLinearEquiv.symm.trans A.toLinearEquiv).trans e.toLinearEquiv) (fun g => by
      obtain ⟨h, rfl⟩ := α.surjective g
      apply LinearMap.ext
      intro y
      have h₁ := LinearMap.congr_fun (e.symm.isIntertwining' h) y
      change e.symm (σ (α h) y) = π h (e.symm y) at h₁
      have h₂ := LinearMap.congr_fun (A.isIntertwining' (δ h)) (e.symm y)
      change A (π (δ.symm (δ h)) (e.symm y)) = π (δ h) (A (e.symm y)) at h₂
      rw [δ.symm_apply_apply] at h₂
      change e (A (e.symm (σ (α h) y))) = σ (η (α h)) (e (A (e.symm y)))
      rw [h₁, h₂, ← hδ h]
      exact LinearMap.congr_fun (e.isIntertwining' (δ h)) (A (e.symm y)))
  refine ⟨C, fun y => ?_, fun f => ?_⟩
  · change e (A (e.symm (e y))) = _
    rw [e.symm_apply_apply]
  · subst μ
    have hcomp := isAdmissible_of_equiv e hπ
    have hpull : Hecke.TestFunction.pullback α.symm.toHomeomorph
        (Hecke.TestFunction.pullback α.toHomeomorph f) = f := by
      apply Hecke.TestFunction.ext
      intro g
      exact congrArg f (α.apply_symm_apply g)
    have hC : C.toLinearMap = e.toLinearEquiv.conj A.toLinearMap := rfl
    rw [← twistedDistribution_eq_of_equivalent ν hπ hcomp e,
      twistedDistribution_comp_equiv α ν σ hσ hcomp, hpull, hC]

/-- The paired operator and both Whittaker consequences in Levi coordinates. -/
theorem leviNormalization : LeviNormalizationStatement.{g, b, m, j, v, x} := by
  intro G _ _ _ _ _ P w _ _ _ _ ν _ ι _ _ r H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hn
    J _ X _ _ π hπ A V _ _ ρ ha e hirr hne c p B Match havail hprod hres hother
  let η := ((α.symm.trans w.levi).trans α).toMulEquiv
  have hδ : Function.Semiconj α w.levi η := by
    intro h
    change α (w.levi h) = α (w.levi (α.symm (α h)))
    rw [α.symm_apply_apply]
  have hη (g : ∀ i, H i) (i : ι) : η g i = θ i (g i) := by
    obtain ⟨h, rfl⟩ := α.surjective g
    rw [← hδ h, hθ]
  have hηc : Continuous η := ((α.symm.trans w.levi).trans α).continuous
  have hηn : ∃ n : ℕ, 0 < n ∧ ∀ g, (⇑η)^[n] g = g := by
    obtain ⟨n, hpos, hiter⟩ := hn
    refine ⟨n, hpos, fun g => ?_⟩
    obtain ⟨h, rfl⟩ := α.surjective g
    rw [← hδ.iterate_right n h, hiter]
  choose C hC htrace using fun a => transport_extension α w.levi η hδ ν (Measure.pi μ) hμ
    (π a) (FiniteTensor.external (ρ a)) (hπ a) (FiniteTensor.isAdmissible_external (ρ a) (ha a))
    (e a) (A a)
  have hprod' : ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
      extensionCharacter (Measure.pi μ) (fun a => FiniteTensor.external (ρ a))
        (fun a => FiniteTensor.isAdmissible_external (ρ a) (ha a)) c C
          (SchwartzBruhat.piTensor f) = ∏ i, z i := by
    intro f z hz
    simp only [extensionCharacter, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, htrace]
    exact hprod f z hz
  intro a hca
  have hop := (blockExtension r μ θ η hη hηc hηn ρ ha hirr hne c p C B Match
    havail hprod' hres hother a hca).1
  have hA (y : X a) : e a (A a y) =
      (p a : ℂ) • PiTensorProduct.map (fun i => (B a i).toLinearMap) (e a y) := by
    rw [← hC a y]
    exact LinearMap.congr_fun hop (e a y)
  exact ⟨hA, whittaker_of_tensor α.toMonoidHom (π a) (ρ a) (e a) r (p a : ℂ)
    (A a).toLinearMap (fun i => (B a i).toLinearMap) hA⟩

end Langlands.Endoscopy.Tempered
