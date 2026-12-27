import Langlands.Stabilization.Geometric.LeviFullRows

/-! # Epsilon maps with values in the measured orbital quotients -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u w t r k e z y

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) (frame : HaarFrame.{u})
    {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))

include hp hV c in
/-- The invariant product on the global span. Every family of local
distribution coordinates is evaluated on the same orbital class. -/
theorem epsilon (a : ∀ v : s, J v →ₗ[ℂ] (D.places.tests v).Q)
    (b : ∀ i, H i →ₗ[ℂ] (D.places.tests i).Q)
    (ha : ∀ (v : s) x, D.places.Projected l v (a v x))
    (hb : ∀ i x, D.places.Compact i (b i x)) :
    ∃! L : globalZero p Set.univ J →ₗ[ℂ] (D.fullTests frame).Q,
      (∀ x, regularValues (D.fullTests frame) (L x) =
        R.epsilon s J (fun v => (regularValues (D.places.tests v)).comp (a v))
          (fun i => (regularValues (D.places.tests i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type y) (N : ∀ i, (D.places.tests i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct D.places.tests N (regularValues (D.fullTests frame) (L x)) =
          R.epsilon s J (fun v => (N v).comp (a v)) (fun i => (N i).comp (b i)) x := by
  obtain ⟨P, hP, hd⟩ := D.places.epsilon l s R J b hb a ha
  let L := (D.fullClass l s hp hV c frame).comp P
  have he (x) : regularValues (D.fullTests frame) (L x) = D.places.regular l s (P x) :=
    D.fullClass_values l s hp hV c frame (P x)
  refine ⟨L, ⟨fun x => (he x).trans (hP x), fun Γ N x => ?_⟩, ?_⟩
  · exact (congrArg (distributionProduct D.places.tests N) (he x)).trans (hd Γ N x)
  intro L' h
  apply LinearMap.ext
  intro x
  exact regularValues_injective _ ((h.1 x).trans ((he x).trans (hP x)).symm)

variable {I : V → Type t} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)

def rowCompact (i : V) (x : (D.localRows d i).Q) : Prop :=
  ∃ u, D.places.Compact i u ∧ readClasses (D.places.tests i) (actRows (d i)) u = x

def rowProjected (i : V) (x : (D.localRows d i).Q) : Prop :=
  ∃ u, D.places.Projected l i u ∧ readClasses (D.places.tests i) (actRows (d i)) u = x

theorem rowCompact_lift (i : V) {x : (D.localRows d i).Q} (h : D.rowCompact d i x) :
    ∃ f : (D.localRows d i).Test, D.places.embed i f ∈ D.places.ordinary i ∧
      (D.localRows d i).classOf f = x := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := (D.places.compact_iff i u).mp hu
  exact ⟨f, hf, rfl⟩

theorem rowProjected_lift (v : s) {x : (D.localRows d v).Q} (h : D.rowProjected l d v x) :
    ∃ f : (D.localRows d v).Test, D.places.embed v f ∈ D.places.special l s v ∧
      (D.localRows d v).classOf f = x := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := D.places.projected_lift l v u hu
  exact ⟨f, hf, rfl⟩

variable (b : ∀ i, H i →ₗ[ℂ] (D.localRows d i).Q)
    (hb : ∀ i x, D.rowCompact d i (b i x))

include hp hV c hb in
/-- The auxiliary product on the entire span, with coefficients already
in the local row quotients. -/
theorem auxiliary (a : ∀ v : s, J v →ₗ[ℂ] (D.localRows d v).Q)
    (ha : ∀ (v : s) x, D.rowProjected l d v (a v x)) :
    ∃! L : globalZero p Set.univ J →ₗ[ℂ] (D.fullRows d frame).Q,
      (∀ x, regularValues (D.fullRows d frame) (L x) =
        R.epsilon s J (fun v => (regularValues (D.localRows d v)).comp (a v))
          (fun i => (regularValues (D.localRows d i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type y) (N : ∀ i, (D.localRows d i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct (D.localRows d) N (regularValues (D.fullRows d frame) (L x)) =
          R.epsilon s J (fun v => (N v).comp (a v)) (fun i => (N i).comp (b i)) x := by
  obtain ⟨P, hP, hd⟩ := LeviEpsilon.epsilon (D.localRows d) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J a b
    (fun i x => D.rowCompact_lift d i (hb i x)) (fun v x => D.rowProjected_lift l s d v (ha v x))
  let L := (D.rowClass d l s hp hV c frame).comp P
  have he (x) : regularValues (D.fullRows d frame) (L x) = D.rowValues d l s (P x) :=
    D.rowClass_values d l s hp hV c frame (P x)
  refine ⟨L, ⟨fun x => (he x).trans (hP x), fun Γ N x => ?_⟩, ?_⟩
  · exact (congrArg (distributionProduct (D.localRows d) N) (he x)).trans (hd Γ N x)
  intro L' h
  apply LinearMap.ext
  intro x
  exact regularValues_injective _ ((h.1 x).trans ((he x).trans (hP x)).symm)

include hp hV c hb in
/-- The principal stable product. The kernel condition applies in the
row quotient, and the exceptional map is only defined on the intersection. -/
theorem principal {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (a : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (D.localRows d v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (ha : ∀ (v : s) x, D.rowProjected l d v (a v x)) :
    ∃! L : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
        (D.fullRows d frame).Q,
      (∀ x, regularValues (D.fullRows d frame) (L x) =
        R.unstableEpsilon s J (fun i => (regularValues (D.localRows d i)).comp (b i)) σ q
          (fun v => (regularValues (D.localRows d v)).comp (a v)) x) ∧
      ∀ (Γ : V → Type y) (N : ∀ i, (D.localRows d i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct (D.localRows d) N (regularValues (D.fullRows d frame) (L x)) =
          R.unstableEpsilon s J (fun i => (N i).comp (b i)) σ q
            (fun v => (N v).comp (a v)) x := by
  obtain ⟨P, hP, hd⟩ := LeviEpsilon.unstable (D.localRows d) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J b
    (fun i x => D.rowCompact_lift d i (hb i x)) σ q hq a hk
    (fun v x => D.rowProjected_lift l s d v (ha v x))
  let L := (D.rowClass d l s hp hV c frame).comp P
  have he (x) : regularValues (D.fullRows d frame) (L x) = D.rowValues d l s (P x) :=
    D.rowClass_values d l s hp hV c frame (P x)
  refine ⟨L, ⟨fun x => (he x).trans (hP x), fun Γ N x => ?_⟩, ?_⟩
  · exact (congrArg (distributionProduct (D.localRows d) N) (he x)).trans (hd Γ N x)
  intro L' h
  apply LinearMap.ext
  intro x
  exact regularValues_injective _ ((h.1 x).trans ((he x).trans (hP x)).symm)

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
