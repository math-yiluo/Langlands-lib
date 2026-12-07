import Langlands.Global.GeneralLinearResidualBlockSwapSemilocalIntegral

/-! # Splitting the semilocal block-swap integral over disjoint sets of places

For disjoint finite sets `S` and `S'` of finite places, the integral over the families of local
`(t + 1) × (r + 1)` matrices at the places of `S ∪ S'` of a function of the sum of their
embeddings is the iterated integral, first over the families at `S'`, then over those at `S`
(Fubini). For the ordinary block-swap twisted kernel, the semilocal integral at `S ∪ S'` is the
integral over the families at `S` of the semilocal integral at `S'` based at the shifted point,
and the semilocal integral at `insert v S` is the integral over one place `v`. See the paired
Markdown. -/

noncomputable section

open MeasureTheory NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein.OpenCellExhaustion

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => r + t + 2
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

/-- On a disjoint union `S ∪ S'`, the sum of the embedded local matrices of the family glued
from `X` on `S` and `X'` on `S'` is the sum of the two partial sums. -/
theorem localMatricesHom_piFinsetUnion [DecidableEq (FinitePlace F)]
    {S S' : Finset (FinitePlace F)} (h : Disjoint S S')
    (X : Π v : S, LocalMat v.1) (X' : Π v : S', LocalMat v.1) :
    localMatricesHom r t (S ∪ S')
        (Equiv.piFinsetUnion (fun v : FinitePlace F => LocalMat v) h (X, X')) =
      localMatricesHom r t S X + localMatricesHom r t S' X' := by
  change ∑ v : ↥(S ∪ S'), localMatrix v.1
      (Equiv.piFinsetUnion (fun v : FinitePlace F => LocalMat v) h (X, X') v) =
    ∑ v : S, localMatrix v.1 (X v) + ∑ v : S', localMatrix v.1 (X' v)
  rw [← Fintype.sum_equiv (Equiv.Finset.union S S' h) _ _ (fun _ => rfl),
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.Finset.union_inl, Equiv.piFinsetUnion_left _ h v.2]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.Finset.union_inr, Equiv.piFinsetUnion_right _ h v.2]

/-- **Fubini over a disjoint union of places.** If `X ↦ f (Σ_{v ∈ S ∪ S'} X_v + Z)` is integrable
for the product of the local measures at the places of `S ∪ S'`, then for almost every family
`X` at `S` the function `X' ↦ f (Σ_{v ∈ S'} X'_v + (Σ_{v ∈ S} X_v + Z))` is integrable at `S'`,
its integral is integrable in `X`, and the integral at `S ∪ S'` is the iterated integral. -/
theorem integral_localMatricesHom_union [DecidableEq (FinitePlace F)]
    {S S' : Finset (FinitePlace F)} (h : Disjoint S S') {f : Mat → ℂ} {Z : Mat}
    (hf : Integrable (fun X => f (localMatricesHom r t (S ∪ S') X + Z))
      (Measure.pi fun v : ↥(S ∪ S') => localBlockSwapMeasure r t v.1)) :
    (∀ᵐ X ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v.1),
        Integrable (fun X' => f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z)))
          (Measure.pi fun v : S' => localBlockSwapMeasure r t v.1)) ∧
      Integrable (fun X => ∫ X', f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z))
          ∂Measure.pi fun v : S' => localBlockSwapMeasure r t v.1)
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1) ∧
      ∫ X, f (localMatricesHom r t (S ∪ S') X + Z)
          ∂Measure.pi (fun v : ↥(S ∪ S') => localBlockSwapMeasure r t v.1) =
        ∫ X, ∫ X', f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z))
          ∂Measure.pi (fun v : S' => localBlockSwapMeasure r t v.1)
          ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v.1) := by
  set e := MeasurableEquiv.piFinsetUnion (π := fun v : FinitePlace F => LocalMat v) h
  have hmp := measurePreserving_piFinsetUnion h (fun v : FinitePlace F => localBlockSwapMeasure r t v)
  set G : (Π v : ↥(S ∪ S'), LocalMat v.1) → ℂ := fun X => f (localMatricesHom r t (S ∪ S') X + Z)
  have hGe : G ∘ e = fun p => f (localMatricesHom r t S' p.2 + (localMatricesHom r t S p.1 + Z)) := by
    funext p
    change f (localMatricesHom r t (S ∪ S')
      (Equiv.piFinsetUnion (fun v : FinitePlace F => LocalMat v) h (p.1, p.2)) + Z) = _
    rw [localMatricesHom_piFinsetUnion h]
    congr 1
    abel
  have hint : Integrable (G ∘ e) _ := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [hGe] at hint
  refine ⟨hint.prod_right_ae, hint.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' G]
  change ∫ p, (G ∘ e) p ∂_ = _
  rw [hGe]
  exact integral_prod _ hint

/-- **The semilocal integral over a disjoint union of places.** If the twisted kernel is
integrable over the families at `S ∪ S'`, then the semilocal integral at `S ∪ S'` based at `Z`
is the integral, over the families `X` at `S`, of the semilocal integral at `S'` based at
`Σ_{v ∈ S} X_v + Z`; the inner integrands are integrable for almost every `X` and the inner
integral is integrable. -/
theorem blockSwapSemilocalIntegral_union [DecidableEq (FinitePlace F)]
    {S S' : Finset (FinitePlace F)} (h : Disjoint S S') {φ : AdelicGL F N → ℂ} {s : ℂ}
    {g : AdelicGL F N} {Z : Mat}
    (hk : Integrable (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t (S ∪ S') X + Z))
      (Measure.pi fun v : ↥(S ∪ S') => localBlockSwapMeasure r t v.1)) :
    (∀ᵐ X ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v.1),
        Integrable (fun X' => blockSwapTwistedKernel φ s g
            (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z)))
          (Measure.pi fun v : S' => localBlockSwapMeasure r t v.1)) ∧
      Integrable (fun X => blockSwapSemilocalIntegral r t S' φ s g (localMatricesHom r t S X + Z))
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1) ∧
      blockSwapSemilocalIntegral r t (S ∪ S') φ s g Z =
        ∫ X, blockSwapSemilocalIntegral r t S' φ s g (localMatricesHom r t S X + Z)
          ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v.1) :=
  integral_localMatricesHom_union h hk

/-- The embedded sum over the singleton `{v}` of the family that is constant equal to `x` is
`localMatrix v x`. -/
theorem localMatricesHom_singleton_piUnique_symm (v : FinitePlace F) (x : LocalMat v) :
    localMatricesHom r t {v}
        ((MeasurableEquiv.piUnique (fun w : ({v} : Finset (FinitePlace F)) => LocalMat w.1)).symm
          x) =
      localMatrix v x := by
  change ∑ w : ({v} : Finset (FinitePlace F)), localMatrix w.1
      ((MeasurableEquiv.piUnique (fun w : ({v} : Finset (FinitePlace F)) => LocalMat w.1)).symm
        x w) = _
  rw [Fintype.sum_unique]
  rfl

variable (r t) in
/-- The integral at the finite place `v` of a function `G` on the adelic matrices, based at
`Z`: the integral of `G (localMatrix v x + Z)` over the local `(t + 1) × (r + 1)` matrices `x`
at `v` for `localBlockSwapMeasure r t v`. -/
def blockSwapPlaceIntegral (v : FinitePlace F) (G : Mat → ℂ) (Z : Mat) : ℂ :=
  ∫ x, G (localMatrix v x + Z) ∂localBlockSwapMeasure r t v

/-- **The semilocal integral at `insert v S`.** For a finite place `v ∉ S`, if the twisted
kernel is integrable over the families at `insert v S`, then the semilocal integral at
`insert v S` based at `Z` is the integral over the local matrices `x` at `v` of the semilocal
integral at `S` based at `localMatrix v x + Z` (`blockSwapPlaceIntegral`); the inner integrands
are integrable for almost every `x` and the inner integral is integrable. -/
theorem blockSwapSemilocalIntegral_insert [DecidableEq (FinitePlace F)]
    {S : Finset (FinitePlace F)} {v : FinitePlace F} (hv : v ∉ S) {φ : AdelicGL F N → ℂ}
    {s : ℂ} {g : AdelicGL F N} {Z : Mat}
    (hk : Integrable
      (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t (insert v S) X + Z))
      (Measure.pi fun w : ↥(insert v S) => localBlockSwapMeasure r t w.1)) :
    (∀ᵐ x ∂localBlockSwapMeasure r t v,
        Integrable (fun X' => blockSwapTwistedKernel φ s g
            (localMatricesHom r t S X' + (localMatrix v x + Z)))
          (Measure.pi fun w : S => localBlockSwapMeasure r t w.1)) ∧
      Integrable (fun x => blockSwapSemilocalIntegral r t S φ s g (localMatrix v x + Z))
        (localBlockSwapMeasure r t v) ∧
      blockSwapSemilocalIntegral r t (insert v S) φ s g Z =
        blockSwapPlaceIntegral r t v (blockSwapSemilocalIntegral r t S φ s g) Z := by
  rw [Finset.insert_eq] at hk ⊢
  obtain ⟨hae, hint, heq⟩ :=
    blockSwapSemilocalIntegral_union (Finset.disjoint_singleton_left.mpr hv) hk
  let e : LocalMat v ≃ᵐ (Π w : ({v} : Finset (FinitePlace F)), LocalMat w.1) :=
    (MeasurableEquiv.piUnique (fun w : ({v} : Finset (FinitePlace F)) => LocalMat w.1)).symm
  have hmp : MeasurePreserving e (localBlockSwapMeasure r t v)
      (Measure.pi fun w : ({v} : Finset (FinitePlace F)) => localBlockSwapMeasure r t w.1) :=
    (measurePreserving_piUnique
      (fun w : ({v} : Finset (FinitePlace F)) => localBlockSwapMeasure r t w.1)).symm _
  have hcomp : ∀ x : LocalMat v, localMatricesHom r t {v} (e x) = localMatrix v x :=
    localMatricesHom_singleton_piUnique_symm v
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
    simpa only [hcomp, Set.mem_ofPred_eq] using hx
  · have := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
    simpa only [Function.comp_def, hcomp] using this
  · rw [heq, blockSwapPlaceIntegral, ← hmp.integral_comp']
    simp only [hcomp]

end Langlands.Global.GeneralLinearResidual
