import Langlands.Global.RationalGLWeakApproximation
import Langlands.Global.GlobalCompletionWeakApproximation
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.Global.AdelicLocalDensity

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (n : ℕ)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- Projection to a finite family of local general linear groups at arbitrary places. -/
def kpMixedProjection (s : Finset (Place K)) :
    AdelicGroupPoints K GLₙ →ₜ* (∀ v : s, PlaceGroupPoints K GLₙ v.val) where
  toFun g v := atPlace K GLₙ v.val g
  map_one' := funext fun v => map_one (atPlace K GLₙ v.val)
  map_mul' g h := funext fun v => map_mul (atPlace K GLₙ v.val) g h
  continuous_toFun := continuous_pi fun v => (atPlace K GLₙ v.val).continuous

private theorem mixed_scalar_dense (s : Finset (Place K)) :
    DenseRange (fun x : K => fun i : s => algebraMap K (placeCompletion K i.val) x) := by
  classical
  let A := (∀ v : InfinitePlace K, InfiniteCompletion K v) ×
    (∀ v : s.toRight, FiniteCompletion K v.val)
  let p : A → ∀ i : s, placeCompletion K i.val := fun a i => match i with
    | ⟨.inl w, _⟩ => a.1 w
    | ⟨.inr v, hv⟩ => a.2 ⟨v, Finset.mem_toRight.mpr hv⟩
  have hc : Continuous p := by
    apply continuous_pi
    rintro ⟨w | v, h⟩
    · exact (continuous_apply w).comp continuous_fst
    · exact (continuous_apply (A := fun v : s.toRight => FiniteCompletion K v.val)
        ⟨v, Finset.mem_toRight.mpr h⟩).comp continuous_snd
  have hs : Function.Surjective p := by
    intro b
    refine ⟨⟨fun w => if h : Sum.inl w ∈ s then b ⟨.inl w, h⟩ else 0,
      fun v => b ⟨.inr v.val, Finset.mem_toRight.mp v.property⟩⟩, ?_⟩
    apply funext; rintro ⟨w | v, h⟩
    · simp [p, h]
    · rfl
  have he : (fun x : K => fun i : s => algebraMap K (placeCompletion K i.val) x) =
      p ∘ numberFieldFiniteCompletionDiagonal K s.toRight := by
    funext x; apply funext; rintro ⟨w | v, h⟩ <;> rfl
  rw [he]
  exact hs.denseRange.comp (denseRange_numberFieldFiniteCompletionDiagonal K s.toRight) hc

private theorem division_of_equiv {A B : Type} [Field A] [Field B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A]
    [IsTopologicalDivisionRing B] (e : A ≃+* B) (h : Continuous e) (h' : Continuous e.symm) :
    IsTopologicalDivisionRing A where
  continuousAt_inv₀ := by
    intro x hx
    simpa only [Function.comp_def, Pi.inv_apply, map_inv₀, RingEquiv.symm_apply_apply] using
      h'.continuousAt.comp (h.continuousAt.inv₀ ((map_ne_zero_iff e e.injective).mpr hx))

open scoped Langlands.TraceFormula.PlaceCompletion

private local instance mixedDivision (i : Place K) :
    IsTopologicalDivisionRing (placeCompletion K i) := by
  cases i with
  | inl w => exact division_of_equiv (B := InfiniteCompletion K w) (RingEquiv.refl _) continuous_id continuous_id
  | inr v => exact division_of_equiv (B := FiniteCompletion K v) (RingEquiv.refl _) continuous_id continuous_id

/-- Rational matrices approximate simultaneous local data at any finite set of places. -/
theorem denseRange_kpMixedProjection_rational (s : Finset (Place K)) :
    DenseRange (fun q : RationalGroupPoints K GLₙ =>
      kpMixedProjection K n s (rational K GLₙ q)) := by
  let e := Homeomorph.piCongrRight fun i : s => (localGLHomeomorph K n i.val).toHomeomorph
  have hd := denseRange_generalLinear_of_denseDiagonal (fun i : s => ↥(placeCompletion K i.val))
    (mixed_scalar_dense K s) n
  have h := e.symm.surjective.denseRange.comp hd e.symm.continuous
  apply Dense.mono _ h
  rintro _ ⟨g, rfl⟩
  obtain ⟨q, rfl⟩ := (GeneralLinearGroupPoints.rationalEquiv K n).surjective g
  refine ⟨q, e.injective ?_⟩
  rw [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact funext fun i => localGLEquiv_atPlace_rational K n i.val q

/-- A closed condition on the adelic group that holds for every truncated rational
point holds for every point truncated to the same set of places. -/
theorem kpMixedApproximation (s : Finset (Place K)) (P : AdelicGroupPoints K GLₙ → Prop)
    (hc : IsClosed {g | P g})
    (hr : ∀ q : RationalGroupPoints K GLₙ, P (truncate K GLₙ s (rational K GLₙ q)))
    (g : AdelicGroupPoints K GLₙ) : P (truncate K GLₙ s g) := by
  let : DecidableEq (Place K) := Classical.decEq _
  have aux (t : Finset (Place K)) (ht : t ⊆ s) :
      ∃ f : (∀ v : s, PlaceGroupPoints K GLₙ v.val) → AdelicGroupPoints K GLₙ,
        Continuous f ∧ ∀ x, f (kpMixedProjection K n s x) = truncate K GLₙ t x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, continuous_const, fun x => (truncate_empty K GLₙ x).symm⟩
    | @insert i t hi ih =>
      obtain ⟨f, hf, he⟩ := ih ((Finset.subset_insert i t).trans ht)
      let v : s := ⟨i, ht (Finset.mem_insert_self _ _)⟩
      refine ⟨fun a => ofPlace K GLₙ i (a v) * f a,
        ((continuous_ofPlace K GLₙ i).comp (continuous_apply v)).mul hf, fun x => ?_⟩
      dsimp only
      rw [he]
      exact (truncate_insert K GLₙ t x i hi).symm
  obtain ⟨f, hf, he⟩ := aux s (Finset.Subset.refl _)
  rw [← he]
  apply (denseRange_kpMixedProjection_rational K n s).induction_on
    (p := fun a => P (f a)) _ (hc.preimage hf)
  intro q
  rw [he]
  exact hr q

end Langlands.KazhdanPatterson
