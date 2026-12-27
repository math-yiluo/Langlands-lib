import Langlands.Stabilization.Geometric.LeviFamilyRows
import Langlands.Stabilization.Geometric.LeviPointwise
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # The invariant epsilon map from the sum over local Levis -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric.LeviTerm

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {T : GeometricTests ζ V} (M : LeviTerm.{u,v,w,r} T) (m : M.M.Index)
  {L : V → Type*} (A : LeviFamily (M.embedding.map m) L)
  {I K : V → Type*} (P : M.basis.AmbientProducts I K)
  {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (c : (∀ i, L i) → ℂ) (W E : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ)
  (C J : ∀ i, Submodule ℂ (H i))

/-- The local invariant difference, restricted to its local test domain,
with the single-place volume factor. The other maps are the base terms. -/
def familyEpsilon :
    EpsilonData (distinguished V (M.embedding.map m)) J M.basis.Γ where
  Γ := I
  loc := P.loc
  a := fun i => LinearMap.pi fun a =>
    c (A.single i) • (E i (A.full i) a - W i (A.full i) a).domRestrict (J i)
  b := fun i => LinearMap.pi (W i (A.base i))

variable [∀ i, Fintype (L i)] (hc : A.Supported c)
  (lower : ∀ i l, l ≠ A.full i → ∀ a, E i l a = W i l a)
  (arch : ∀ i : V, ¬i.val.isRight → ∀ a, E i (A.full i) a = W i (A.full i) a)

include hc lower arch in
theorem family_splits (f : ∀ i, H i) :
    (M.familyEpsilon m A P c W E J).SplitsAt f (fun γ =>
      P.familyValues c (fun i l a => E i l a (f i)) γ -
      P.familyValues c (fun i l a => W i l a (f i)) γ) := by
  let w (γ : M.basis.Γ) (i : V) (l : L i) := W i l (P.loc γ i) (f i)
  let e (γ : M.basis.Γ) (i : V) (l : L i) := E i l (P.loc γ i) (f i)
  let d (γ : M.basis.Γ) := A.factors c
    (fun i => e γ i (A.full i) - w γ i (A.full i)) (fun i => w γ i (A.base i))
  refine ⟨d, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro γ
    exact A.difference hc (w γ) (e γ) fun i l hl =>
      DFunLike.congr_fun (lower i l hl (P.loc γ i)) (f i)
  · intro γ
    apply A.omitted hc
    intro i hi
    exact Or.inl (sub_eq_zero.mpr (DFunLike.congr_fun (arch i hi (P.loc γ i)) (f i)))

variable {X : V → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ H T.space}
  (D : ProductEvaluation p X)

include hc lower arch in
/-- Localization of the constructed weighted distributions on a span of
products. No finiteness of a global coefficient sum is used. -/
theorem withFamily_localized (Q : (∀ i, H i) → Prop)
    (hq : ∀ f, Q f → (M.familyEpsilon m A P c W E J).Allowed f)
    (t : T.space) (ht : t ∈ products p Q) (γ : M.basis.Γ) :
    (M.withFamily P D c W E).endoscopicWeighted γ t -
      (M.withFamily P D c W E).weighted γ t =
        (M.familyEpsilon m A P c W E J).localized D t γ := by
  refine (M.familyEpsilon m A P c W E J).localized_eq D Q _ rfl
    (fun x => (M.withFamily P D c W E).endoscopicWeighted x -
      (M.withFamily P D c W E).weighted x) ?_ t ht γ
  intro f hf
  refine ⟨hq f hf, ?_⟩
  simp only [LinearMap.sub_apply, withFamily_endoscopic, withFamily_invariant]
  exact M.family_splits m A P c W E J hc lower arch f

include hc lower arch in
/-- For the forms constructed by transfer inversion, the fixed block
equals the invariant trace without further global splitting hypotheses. -/
theorem withFamily_trace
    (Y : TraceExpansion M.toCase ↥(distinguished V (M.embedding.map m)))
    (hy : Y.InvariantInput)
    (hlift : (M.familyEpsilon m A P c W E J).LocalLifts C Y.tests M.basis.invariant)
    (t : T.space) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    (∑ᶠ γ, M.coefficients.a γ * ((M.withFamily P D c W E).endoscopicWeighted γ t -
        (M.withFamily P D c W E).weighted γ t)) =
      Y.hatInvariant ((M.familyEpsilon m A P c W E J).localized D t) := by
  let ε := M.familyEpsilon m A P c W E J
  rw [Y.hatInvariant_apply geometricExpansion hy (ε.localized D t) (hlift.invariant D t ht)]
  rw [D.twoPlaceZero_eq C J] at ht
  exact finsum_congr fun γ => congrArg (M.coefficients.a γ * ·)
    (M.withFamily_localized m A P c W E J hc lower arch D _
      (fun f h => ε.allowed_of_mem h.2) t ht γ)

variable (hi : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → ∀ γ,
    M.weighted γ (p f) = P.familyValues c (fun i l a => W i l a (f i)) γ)
  (he : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → ∀ δ,
    M.basis.weightedTransfer _ M.endoscopicWeighted δ (p f) =
      P.familyRows c (fun i l a => E i l a (f i)) δ)

include hc lower arch hi he in
/-- The same conclusion for supplied weighted forms from the ordinary
splitting formula and equations in the extended coordinates. -/
theorem family_localized (t : T.space) (ht : t ∈ twoPlaceZero p C Set.univ J)
    (γ : M.basis.Γ) :
    M.endoscopicWeighted γ t - M.weighted γ t =
      (M.familyEpsilon m A P c W E J).localized D t γ := by
  let ε := M.familyEpsilon m A P c W E J
  refine ε.localized_eq D _ _ (D.twoPlaceZero_eq C J)
    (fun x => M.endoscopicWeighted x - M.weighted x) ?_ t ht γ
  rintro f ⟨hf, hj⟩
  refine ⟨ε.allowed_of_mem hj, ?_⟩
  simp only [LinearMap.sub_apply, hi f hf hj, M.endoscopic_of_rows P c E f (he f hf hj)]
  exact M.family_splits m A P c W E J hc lower arch f

include hc lower arch hi he in
/-- The invariant trace on the fixed Levi block. Local representatives
that preserve the two cuspidal places suffice. -/
theorem family_trace
    (Y : TraceExpansion M.toCase ↥(distinguished V (M.embedding.map m)))
    (hy : Y.InvariantInput)
    (hlift : (M.familyEpsilon m A P c W E J).LocalLifts C Y.tests M.basis.invariant)
    (t : T.space) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    (∑ᶠ γ, M.coefficients.a γ * (M.endoscopicWeighted γ t - M.weighted γ t)) =
      Y.hatInvariant ((M.familyEpsilon m A P c W E J).localized D t) := by
  rw [Y.hatInvariant_apply geometricExpansion hy
    ((M.familyEpsilon m A P c W E J).localized D t) (hlift.invariant D t ht)]
  exact finsum_congr fun γ => congrArg (M.coefficients.a γ * ·)
    (M.family_localized m A P c W E C J hc lower arch D hi he t ht γ)

end Langlands.Stabilization.Geometric.LeviTerm
