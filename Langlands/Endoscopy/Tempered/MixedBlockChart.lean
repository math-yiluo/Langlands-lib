import Langlands.Endoscopy.Tempered.MixedBlockChartStatement
import Langlands.Endoscopy.Tempered.BlockPermutation
import Langlands.Endoscopy.Tempered.SignedCycleModelsProof
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.CycleNormalizationProof
import Langlands.Endoscopy.Tempered.BlockExtensionProof
import Langlands.Endoscopy.Tempered.ResidualSlotProof
import Langlands.Representation.TensorProduct.MultiplicityCancellation

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered Whittaker FiniteTensor
open scoped Classical TensorProduct
universe u v w i g r o a e l z d₀ b d q

namespace MixedBlockChart

/-- Restriction to the first factor turns the second one into a trivial multiplicity. -/
private theorem cancelResidual {G H : Type*} [Group G] [Group H] {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ G V) (ρ : Representation ℂ H Z)
    (τ : (G × H) ≃* (G × H)) (θ : G ≃* G)
    (hτ : ∀ x, τ (x, 1) = (θ x, 1))
    (E : Representation.Equiv ((Induction.BinaryTensor.external π ρ).comp τ.symm.toMonoidHom)
      (Induction.BinaryTensor.external π ρ)) (hi : π.IsIrreducible) (hr : ρ.IsIrreducible) :
    Nonempty (Extension θ π) := by
  let σ : Representation ℂ G V := π.comp θ.toMonoidHom
  let : σ.IsIrreducible :=
    Induction.isIrreducible_comp_of_surjective π θ.toMonoidHom θ.surjective hi
  let : Nontrivial Z := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) ρ.asModule
  let idZ := Representation.trivial ℂ G Z
  suffices Nonempty ((π.tprod idZ).Equiv (σ.tprod idZ)) from
    this.elim (TensorMultiplicity.nonempty_equiv_of_tensor_trivial π σ)
  refine ⟨Representation.Equiv.mk E.toLinearEquiv fun x => ?_⟩
  have h := E.isIntertwining' (τ (x, 1))
  change E.toLinearMap.comp (Induction.BinaryTensor.external π ρ (τ.symm (τ (x, 1)))) =
    (Induction.BinaryTensor.external π ρ (τ (x, 1))).comp E.toLinearMap at h
  rw [τ.symm_apply_apply, hτ] at h
  simpa [Induction.BinaryTensor.external, Representation.tprod_apply, σ, idZ,
    Representation.trivial] using h

/-- Conjugate a forward extension into matrix coordinates. -/
private theorem conjugate {H K : Type*} [Group H] [Group K] {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {π : Representation ℂ H X} {ρ : Representation ℂ K Y}
    {α : H ≃* K} {θ : H ≃* H} {η : K ≃* K}
    (h : ∀ x, α (θ x) = η (α x)) (e : π.Equiv (ρ.comp α.toMonoidHom))
    (U : Extension θ π) : ∃ A : Extension η ρ, ∀ y, e (U y) = A (e y) := by
  refine ⟨Representation.Equiv.mk ((e.symm.toLinearEquiv.trans U.toLinearEquiv).trans
    e.toLinearEquiv) ?_, fun y => ?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := α.surjective g
    apply LinearMap.ext
    intro z
    have h₁ : e.symm (ρ (α x) z) = π x (e.symm z) :=
      LinearMap.congr_fun (e.symm.isIntertwining' x) z
    have h₂ : U (π x (e.symm z)) = π (θ x) (U (e.symm z)) :=
      LinearMap.congr_fun (U.isIntertwining' x) _
    change e (U (e.symm (ρ (α x) z))) = ρ (η (α x)) (e (U (e.symm z)))
    rw [h₁, h₂, ← h]
    exact LinearMap.congr_fun (e.isIntertwining' (θ x)) _
  · change e (U y) = e (U (e.symm (e y)))
    rw [e.symm_apply_apply]

private theorem localArrow {G : ℕ → Type e} [∀ n, Group (G n)]
    (T : ∀ n, G n ≃* G n) (N : ∀ n, Subgroup (G n)) (χ : ∀ n, N n →* ℂˣ)
    (hc : ∀ n, PreservesCharacter (T n).toMonoidHom (N n) (χ n))
    {a b : ℕ} (h : a = b) (s : ZMod 2) :
    ∃ t : G a ≃* G b, (∀ g, t g = flipBy (T b) s (cast (congrArg G h) g)) ∧
      ∀ u : N a, ∃ w : N b, w.val = t u.val ∧ χ b w = χ a u := by
  subst b
  by_cases hs : s = 0
  · exact ⟨MulEquiv.refl _, fun g => by simp [flipBy, hs], fun u => ⟨u,rfl,rfl⟩⟩
  refine ⟨T a, fun g => by simp [flipBy, hs], fun u => ?_⟩
  have hu : (T a).toMonoidHom u ∈ N a := by
    change u.val ∈ (N a).comap (T a).toMonoidHom
    rw [(hc a).1]
    exact u.property
  exact ⟨⟨_,hu⟩,rfl,(hc a).2 u hu⟩

private theorem productAction {I : Type*} [Fintype I] {G : I → Type e} [∀ k, Group (G k)]
    {V : I → Type b} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (ρ : ∀ k, Representation ℂ (G k) (V k)) (N : ∀ k, Subgroup (G k))
    (χ : ∀ k, N k →* ℂˣ) (ℓ : ∀ k, functionals (N k) (χ k) (ρ k)) (n : ∀ k, N k) :
    let L := productFunctional (fun k => (ℓ k).val)
    L.comp (external ρ (fun k => n k)) = ((∏ k, χ k (n k) : ℂˣ) : ℂ) • L := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    external_tprod, productFunctional_tprod, LinearMap.smul_apply, smul_eq_mul, Units.coe_prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => (ℓ k).property (n k) (y k)

section Cycles
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Type*} [Group H] {G : ι → Type*} [∀ k, Group (G k)]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : ι → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {π : Representation ℂ H V} {Y : ∀ k, Representation ℂ (G k) (W k)}

/-- On a cycle axis the transported functional restricts to a Whittaker form.
Applying the normalized operators one slot at a time therefore preserves it. -/
private theorem normalizedTensor (γ : H ≃* (∀ k, G k)) (θ : H ≃* H)
    (η : ∀ k, G k ≃* G k) (hη : ∀ x k, γ (θ x) k = η k (γ x k))
    (e : π.Equiv ((external Y).comp γ.toMonoidHom)) (Ω : Module.Dual ℂ V)
    (U : Extension θ π) (uniq : ∀ U' : Extension θ π, Ω.comp U'.toLinearMap = Ω → U' = U)
    (N : ∀ k, Subgroup (G k)) (χ : ∀ k, N k →* ℂˣ)
    (axis : ∀ k (u : N k) y, Ω (π (γ.symm (Pi.mulSingle k u.val)) y) = (χ k u : ℂ) * Ω y)
    (T : ∀ k, Extension (η k) (Y k))
    (fix : ∀ k (ω : functionals (N k) (χ k) (Y k)), ω.val.comp (T k).toLinearMap = ω.val) :
    ∀ y, e (U y) = PiTensorProduct.map (fun k => (T k).toLinearMap) (e y) := by
  let L := Ω.comp e.symm.toLinearMap
  let B := fun k => (T k).toLinearMap
  have oneSlot (k : ι) : L.comp (PiTensorProduct.map (slot k (B k))) = L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro z
    let ℓ := L.comp ((PiTensorProduct.tprod ℂ).toLinearMap z k)
    have mem : ℓ ∈ functionals (N k) (χ k) (Y k) := by
      intro u v
      let t := PiTensorProduct.tprod ℂ (Function.update z k v)
      have he := LinearMap.congr_fun (e.symm.isIntertwining' (γ.symm (Pi.mulSingle k u.val))) t
      change e.symm (external Y (γ (γ.symm (Pi.mulSingle k u.val))) t) =
        π (γ.symm (Pi.mulSingle k u.val)) (e.symm t) at he
      unfold t at he
      rw [γ.apply_symm_apply, external_mulSingle, map_slot_tprod_update] at he
      change Ω (e.symm (PiTensorProduct.tprod ℂ (Function.update z k (Y k u v)))) =
        (χ k u : ℂ) * Ω (e.symm t)
      rw [he, axis]
    have h := LinearMap.congr_fun (fix k ⟨ℓ, mem⟩) (z k)
    change L (PiTensorProduct.tprod ℂ (Function.update z k (B k (z k)))) =
      L (PiTensorProduct.tprod ℂ (Function.update z k (z k))) at h
    rw [← map_slot_tprod_update, Function.update_eq_self] at h
    exact h
  let D := tensorExtension η (MulEquiv.piCongrRight η) (fun _ _ => rfl) Y T 1
  let A := extensionTransport (η := θ) (θ := MulEquiv.piCongrRight η) γ.toMonoidHom
    (fun x => funext (hη x)) e D
  have hD : D.toLinearMap = PiTensorProduct.map B :=
    (tensorExtension_toLinearMap η (MulEquiv.piCongrRight η) (fun _ _ => rfl) Y T 1).trans
      (one_smul ℂ (PiTensorProduct.map B))
  have hA : A = U := uniq A (by
    apply LinearMap.ext
    intro z
    change L (D.toLinearMap (e z)) = Ω z
    rw [hD]
    exact map_induction B (fun y => L y = Ω z)
      (fun k y hy => (LinearMap.congr_fun (oneSlot k) y).trans hy) (e z)
      (congrArg Ω (e.symm_apply_apply z)))
  intro y
  rw [← hA, ← hD]
  exact e.apply_symm_apply (D (e y))

end Cycles

section
variable {H K : Type*} [Group H] [Group K]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {π : Representation ℂ H X} {ρ : Representation ℂ K Y}

private theorem chartTrace (β : H ≃ₜ* K) (ν : Measure H) [ν.IsHaarMeasure]
    (μ : Measure K) [μ.IsHaarMeasure] (hμ : ν.map β = μ) (ha : IsAdmissible π)
    (hb : IsAdmissible ρ) (e : π.Equiv (ρ.comp β.toMonoidHom)) (U : Module.End ℂ X)
    (A : Module.End ℂ Y) (he : ∀ y, e (U y) = A (e y)) (f : SchwartzBruhat K) :
    twistedDistribution ν π ha U (Hecke.TestFunction.pullback β.toHomeomorph f) =
      twistedDistribution μ ρ hb A f := by
  subst μ
  have ht := isAdmissible_of_equiv e ha
  have hA : e.toLinearEquiv.conj U = A := by
    apply LinearMap.ext
    intro y
    change e (U (e.symm y)) = A y
    rw [he, e.apply_symm_apply]
  have hp : Hecke.TestFunction.pullback β.symm.toHomeomorph
      (Hecke.TestFunction.pullback β.toHomeomorph f) = f := by
    apply Hecke.TestFunction.ext
    intro g
    exact congrArg f (β.apply_symm_apply g)
  rw [← twistedDistribution_eq_of_equivalent ν ha ht e, twistedDistribution_comp_equiv β ν ρ hb ht,
    hp, hA]
end

end MixedBlockChart

open MixedBlockChart in
set_option maxHeartbeats 10500000 in
/-- Apply the matrix calculation in the original induction coordinates. -/
theorem mixedBlockChart : MixedBlockChartStatement.{u,v,w,i,g,r,o,a,e,l,z,d₀,b,d,q} := by
  intro W _ _ K B D x p L _ _ P w T θ ε hw occ ih F _ E _ _ _ _ _ σ hσ hc G _ _ _ _ _ μ _ N χ hχ
    I d α τ hd s hμ hα V _ _ ρ ha ℓ hi hrank hn R e₀ Ω
  let δ := (α.symm.trans θ).trans α
  have hδ (x) : δ x = permuteBlocks d τ hd s (H := G) (fun n => glTwist σ n hσ) x := by
    change α (θ (α.symm x)) = _
    rw [hα, α.apply_symm_apply]
  have he (x) : α.toMulEquiv (θ.toMulEquiv x) = δ.toMulEquiv (α.toMulEquiv x) :=
    (hα x).trans (hδ (α x)).symm
  constructor
  · obtain ⟨_,_,_,m,hm,_,_,_,_,h⟩ := blockRegrouping.{0,e,0} d τ hd s
    have per : ∀ x, (⇑δ)^[m] x = x := by
      rw [funext hδ]
      exact (h (H := G) (fun n => glTwistContinuous σ n hσ hc) (fun n => glTwist_glTwist σ n hσ)).1
    have semi : Function.Semiconj α θ δ := he
    exact ⟨m,hm,fun x => α.injective ((semi.iterate_right m x).trans (per (α x)))⟩
  have hgl : (p.glModel L).IsIrreducible := by
    let : ∀ j, (L.factor (p.gl j)).representation.IsIrreducible :=
      fun j => (L.rep (p.gl j)).val.exists_eq.choose_spec.1
    exact FiniteTensor.isIrreducible_external (fun j => (L.factor (p.gl j)).representation)
      (fun j φ => (admissibleSchur_scalarEndomorphism _ (L.rep (p.gl j)).property
        (L.rep (p.gl j)).val.exists_eq.choose_spec.1 φ).exists)
  obtain ⟨k⟩ := occ
  let c := (B.packet p.residual).toSupport k
  obtain ⟨U₀⟩ := cancelResidual (p.glModel L) ((B.group p.residual).model c.val).representation
    w.act.toMulEquiv θ.toMulEquiv (fun g => by
      change w.act (g, 1) = (θ g, 1)
      rw [hw]
      simp) (T c).extension hgl c.val.val.exists_eq.choose_spec.1
  obtain ⟨A₀,_⟩ := conjugate he e₀ U₀
  let Λ := productFunctional (fun k => (ℓ k).val)
  choose t ht' htc using fun k => localArrow (G := G) (fun n => glTwist σ n hσ) N χ hχ (hd k) (s k)
  obtain ⟨_,hΛ,hperm⟩ := blockPermutation ρ (fun k => N (d k)) (fun k => χ (d k)) ℓ hi hrank hn
  obtain ⟨A,hA,hu,hall,_,_⟩ := hperm δ.toMulEquiv τ t (by
    intro x k
    rw [ht']
    exact congrFun (hδ x) k) htc ⟨A₀⟩
  let U := extensionTransport (η := θ.toMulEquiv) (θ := δ.toMulEquiv) α.toMonoidHom he e₀ A
  have huA (y) : e₀ (U y) = A (e₀ y) := e₀.apply_symm_apply _
  have hΩ : Ω ≠ 0 := by
    intro h
    apply hΛ
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := e₀.toLinearEquiv.surjective z
    exact LinearMap.congr_fun h y
  have hU : Ω.comp U.toLinearMap = Ω := by
    apply LinearMap.ext
    intro y
    change Λ (e₀ (U y)) = Λ (e₀ y)
    rw [huA]
    exact LinearMap.congr_fun hA _
  have huniq (U' : Extension θ.toMulEquiv (p.glModel L)) (hv : Ω.comp U'.toLinearMap = Ω) :
      U' = U := by
    obtain ⟨A',he'⟩ := conjugate he e₀ U'
    have eq := hu A' (by
      apply LinearMap.ext
      intro z
      obtain ⟨y,rfl⟩ := e₀.toLinearEquiv.surjective z
      change Λ (A' (e₀ y)) = Λ (e₀ y)
      rw [← he']
      exact LinearMap.congr_fun hv y)
    apply Representation.Equiv.ext
    funext y
    apply e₀.toLinearEquiv.injective
    change e₀ (U' y) = e₀ (U y)
    rw [he', eq, huA]
  refine ⟨U,hΩ,hU,huniq,?_,?_⟩
  · intro M ψ axis ω
    let ω' := ω.val.comp e₀.symm.toLinearMap
    have hh := hall ω' (by
      intro k v y
      obtain ⟨u,hu,hχu⟩ := axis k v
      have h : e₀.symm (R (α u.val) y) = p.glModel L u.val (e₀.symm y) :=
        LinearMap.congr_fun (e₀.symm.isIntertwining' u.val) y
      change ω.val (e₀.symm (R (Pi.mulSingle k v.val) y)) = (χ (d k) v : ℂ) * ω.val (e₀.symm y)
      rw [← hu,h,← hχu]
      exact ω.property u _)
    apply LinearMap.ext
    intro y
    have h := LinearMap.congr_fun hh (e₀ y)
    change ω.val (e₀.symm (A (e₀ y))) = ω.val (e₀.symm (e₀ y)) at h
    rw [e₀.symm_apply_apply] at h
    exact h
  obtain ⟨C,n,hdim,β,η,b₀,hs,hpos,hpar,hcast,hβ,hη,ht,hmap,hchar,hmodel⟩ :=
    signedCycleModels.{0,e,z,g,max g r} d τ hd s (H := G)
      (fun n => glTwistContinuous σ n hσ hc) (fun n => glTwist_glTwist σ n hσ)
  have hmem (i) : n i ∈ p.levi.blocks := by
    rw [← hdim i 0]
    exact List.mem_ofFn.mpr ⟨C.pos ⟨i,0⟩,rfl⟩
  have hsmall (i) : n i < x.G.degree := by
    rw [← hdim i 0]
    exact p.gl_smaller (C.pos ⟨i,0⟩)
  have hrot : ∀ i a k, η i a k = if k = Fin.last (C.m i) then
      cycleTwist σ hσ (n i) (C.sign i) (a (finRotate (C.m i + 1) k))
      else a (finRotate (C.m i + 1) k) := by
    intro i a k
    rw [ht]
    by_cases hi : C.sign i = 0
    · simp only [flipBy, cycleTwist, hi, ite_true, MulEquiv.refl_apply]
    · simp only [flipBy, cycleTwist, ite_eq_right hi]; rfl
  let γ := α.trans β
  have hγ (x i) : γ (θ x) i = η i (γ x i) := by
    change β (α (θ x)) i = η i (β (α x) i)
    rw [hα]
    exact hη (α x) i
  let μ' := fun i => Measure.pi fun _ : Fin (C.m i + 1) => μ (n i)
  have hmapγ : (blocks p L).haar.map γ = Measure.pi μ' := by
    change Measure.map (β ∘ α) (blocks p L).haar = _
    rw [← Measure.map_map (show Measurable β from β.continuous.measurable)
      (show Measurable α from α.continuous.measurable), hμ]
    exact hmap μ
  refine ⟨C,n,hdim,γ,η,b₀,hsmall,hs,hpos,hpar,hcast,fun x => hβ (α x),hγ,hrot,hmapγ,?_⟩
  intro Z σ₀ ρ₀ Φ
  let Uinv : Representation.Equiv ((p.glModel L).comp θ.symm.toMonoidHom) (p.glModel L) :=
    Representation.Equiv.mk U.toLinearEquiv (fun z => by
      have h := U.isIntertwining' (θ.symm z)
      change U.toLinearMap.comp (p.glModel L (θ.symm z)) =
        (p.glModel L (θ (θ.symm z))).comp U.toLinearMap at h
      rw [θ.apply_symm_apply] at h
      exact h)
  obtain ⟨⟨b⟩,hY⟩ := hmodel θ.toMulEquiv α.toMulEquiv hα ρ (fun k => ⟨ha k, hi k⟩)
    (p.glModel L) e₀ Uinv
  let ha₀ : ∀ i, IsAdmissible (ρ₀ i) := fun i => (hY i).1
  refine ⟨ha₀,fun i => ⟨(hY i).2.1, (hY i).2.2.2.2.1⟩,?_⟩
  intro Single hsingle s₀ cuts target
  let Y := fun i => external (fun _ : Fin (C.m i + 1) => ρ₀ i)
  let Match := fun i => CycleMatch (μ (n i)) (C.m i) (Single i)
  let N' := fun i => cycleSubgroup (N (n i)) (C.m i)
  let χ' := fun i => cycleCharacter (N (n i)) (C.m i) (χ (n i))
  have hcy (i) : IsGLCycle.{l,e,e,z,z} σ hσ (n i) (C.m i) (C.sign i)
      (μ' i) (η i) (N' i) (χ' i) (Y i) (Match i) := by
    have h1 : Module.finrank ℂ (functionals (N (n i)) (χ (n i)) (ρ₀ i)) = 1 :=
      ((hY i).2.2.2.2.2 N χ).trans (hrank _)
    obtain ⟨ω,hω,hspan⟩ := finrank_eq_one_iff'.mp h1
    exact (glCycleSource.{u,v,w,i,g,max g r,o,a,e,l,z,d₀,z}.2 B D x.G p.levi ih (n i) (hmem i)
      σ hσ (C.sign i) (μ (n i)) (ρ₀ i) (ha₀ i) (N (n i)) (χ (n i)) ω (Single i) hω
      (fun L => (hspan L).imp fun _ h => h.symm) (hsingle i) (C.m i) (η i) (hrot i) (Y i)
      ⟨Representation.Equiv.refl _⟩).2
  have hmatch := fun i => cycleNormalization σ hσ (n i) (C.m i) (C.sign i)
    (μ' i) (η i) (N' i) (χ' i) (Y i) (hY i).2.2.1 (Match i) (hcy i)
  choose Tcy hTcy using fun i => (hmatch i).2
  have haxis (i) (u : N' i) y : Ω (p.glModel L (γ.symm (Pi.mulSingle i u.val)) y) =
      (χ' i u : ℂ) * Ω y := by
    obtain ⟨axis,haxis⟩ := (hchar N χ hχ).2 i
    have hcoord : α (γ.symm (Pi.mulSingle i u.val)) = fun k => (axis u k).val := by
      apply β.injective
      exact (γ.apply_symm_apply _).trans (haxis u).1.symm
    have h := productAction ρ (fun k => N (d k)) (fun k => χ (d k)) ℓ (axis u)
    rw [(haxis u).2] at h
    have h₀ (g) : e₀ (p.glModel L g y) = R (α g) (e₀ y) :=
      LinearMap.congr_fun (e₀.isIntertwining' g) y
    change Λ (e₀ (p.glModel L (γ.symm (Pi.mulSingle i u.val)) y)) = _
    rw [h₀, hcoord]
    exact LinearMap.congr_fun h (e₀ y)
  have hreg := normalizedTensor γ.toMulEquiv θ.toMulEquiv η hγ b Ω U huniq N' χ' haxis Tcy
    (fun i => (hTcy i).2)
  obtain ⟨R₀,hR₀,Γ,O₀⟩ := target
  let := hR₀
  obtain ⟨O,Et,S,ht,H,ζ,stable,hstable,law⟩ := O₀
  have hσ₀ (i) : Continuous (σ₀ i) := by
    change Continuous (cycleTwist σ hσ (n i) (C.sign i))
    unfold cycleTwist
    split
    · exact continuous_id
    · exact (glTwistContinuous σ (n i) hσ hc).continuous
  have hcont (i) : Continuous (η i) := by
    apply continuous_pi
    intro k
    simp only [hrot]
    split
    · exact (hσ₀ i).comp (continuous_apply _)
    · exact continuous_apply _
  refine ⟨C.n,Z,inferInstance,σ₀,hσ₀,C.m,R₀,hR₀,Γ,fun i => (η i).toMonoidHom,hcont,
    O,Et,Single,S,ht,fun i => (hmatch i).1,H,γ,ζ,stable,?_,hstable,law⟩
  intro f z hz
  let Acy := fun i => (Tcy i).toLinearMap
  let : ∀ i, (μ' i).IsHaarMeasure :=
    fun i => Measure.pi.isHaarMeasure (fun _ : Fin (C.m i + 1) => μ (n i))
  have trace := chartTrace γ (blocks p L).haar (Measure.pi μ') hmapγ
    (p.glModel_admissible L) (isAdmissible_external Y (fun i => (hY i).2.2.1)) b U.toLinearMap
    (PiTensorProduct.map Acy) hreg (SchwartzBruhat.piTensor f)
  refine trace.trans ?_
  rw [twistedDistribution_external_piTensor μ' Y (fun i => (hY i).2.2.1) Acy f]
  exact Finset.prod_congr rfl fun i _ => (hTcy i).1 _ _ (hz i)

end Langlands.Endoscopy.Tempered
