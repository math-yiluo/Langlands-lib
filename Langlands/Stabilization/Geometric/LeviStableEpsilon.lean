import Langlands.Stabilization.Geometric.LeviCommonTests
import Langlands.Stabilization.Geometric.LeviFullEpsilon

/-! Global epsilon maps into the stable quotient of the height domain. -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u w k e r z
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V} (c : l.Center Z W)
    {D : LeviMeasuredPlaces.{u,w} ζ K}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (C : ∀ δ, D.FactorChoice δ)
    (r : ∀ (δ : ζ.RegularStableClass V) (i : V), ↥(factors δ i) → ℂˣ)
    (hd : ∀ δ (p : Box δ), RegularOrbit.Admissible (ζ := ζ) (V := V) δ p)
    (a : ζ.RegularStableClass V → ℂˣ)
    (hr : ∀ δ (p : FactorChoice.Allowed δ), (C δ).ratio N p = a δ * ∏ i, r δ i (p.val i))

abbrev stableTarget (B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)) :=
  (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space ⧸ B.stablyNull

abbrev projectedTests (i : V) :=
  D.localRows (I := fun _ => ζ.RegularStableClass V) (regularRows C r) i

/-- Stable regular values with the scalar converting them to the diagonal
of the tensor product of the projected local rows. -/
def scaledRead : stableTarget B →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => (a δ : ℂ) • ((LinearMap.proj δ).comp (stableRead N))

theorem scaledRead_injective : Function.Injective (scaledRead N a) := by
  intro x y h
  apply stableRead_injective N
  exact funext fun δ => mul_left_cancel₀ (Units.ne_zero (a δ)) (congrFun h δ)

section Realization
variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (Y : X →ₗ[ℂ] ((V → ζ.RegularStableClass V) → ℂ))

include hp c hd hr in
/-- A lift of all tensor values gives a stable output characterized
by the diagonal values alone. It has a linear lift on the full group. -/
theorem stable_output (P : X →ₗ[ℂ] D.places.functions l s)
    (hP : ∀ x, D.rowValues (I := fun _ => ζ.RegularStableClass V)
      (regularRows C r) l s (P x) = Y x) :
    ∃! L : X →ₗ[ℂ] stableTarget B,
      (∀ x δ, scaledRead N a (L x) δ = Y x (fun _ => δ)) ∧
      ∃ Q : X →ₗ[ℂ] D.places.functions l s, L = (D.stableSpan l s hV hp c B).comp Q ∧
        ∀ x, D.rowValues (I := fun _ => ζ.RegularStableClass V)
          (regularRows C r) l s (Q x) = Y x := by
  let L := (D.stableSpan l s hV hp c B).comp P
  have he (x : X) (δ) : scaledRead N a (L x) δ = Y x (fun _ => δ) :=
    (stableSpan_read l s hp hV c N C r hd a hr (P x) δ).symm.trans
      (congrFun (hP x) (fun _ => δ))
  refine ⟨L, ⟨he, P, rfl, hP⟩, ?_⟩
  intro L' h
  exact LinearMap.ext fun x => scaledRead_injective N a
    (funext fun δ => (h.1 x δ).trans (he x δ).symm)

end Realization

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))
    (b : ∀ i, H i →ₗ[ℂ] (projectedTests C r i).Q)
    (hb : ∀ i x, D.rowCompact (I := fun _ => ζ.RegularStableClass V)
      (regularRows C r) i (b i x))

include hp c hd hr hb in
theorem stable_auxiliary (d : ∀ v : s, J v →ₗ[ℂ] (projectedTests C r v).Q)
    (hd' : ∀ (v : s) x, D.rowProjected (I := fun _ => ζ.RegularStableClass V)
      l (regularRows C r) v (d v x)) :
    let Y := R.epsilon s J (fun v => (regularValues (projectedTests C r v)).comp (d v))
      (fun i => (regularValues (projectedTests C r i)).comp (b i))
    ∃! L : globalZero p Set.univ J →ₗ[ℂ] stableTarget B,
      (∀ x δ, scaledRead N a (L x) δ = Y x (fun _ => δ)) ∧
      ∃ Q : globalZero p Set.univ J →ₗ[ℂ] D.places.functions l s,
        L = (D.stableSpan l s hV hp c B).comp Q ∧
        ∀ x, D.rowValues (I := fun _ => ζ.RegularStableClass V)
          (regularRows C r) l s (Q x) = Y x := by
  intro Y
  obtain ⟨P, hP, _⟩ := LeviEpsilon.epsilon.{u,u,u,0,r,k,e}
    (projectedTests C r) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J d b
    (fun i x => D.rowCompact_lift (I := fun _ => ζ.RegularStableClass V)
      (regularRows C r) i (hb i x))
    (fun v x => D.rowProjected_lift (I := fun _ => ζ.RegularStableClass V)
      l s (regularRows C r) v (hd' v x))
  exact stable_output l s hp c N C r hd a hr Y P hP

include hp c hd hr hb in
theorem stable_principal {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ]
      (projectedTests C r v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hd' : ∀ (v : s) x, D.rowProjected (I := fun _ => ζ.RegularStableClass V)
      l (regularRows C r) v (d v x)) :
    let Y := R.unstableEpsilon s J
      (fun i => (regularValues (projectedTests C r i)).comp (b i)) σ q
      (fun v => (regularValues (projectedTests C r v)).comp (d v))
    ∃! L : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] stableTarget B,
      (∀ x δ, scaledRead N a (L x) δ = Y x (fun _ => δ)) ∧
      ∃ Q : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
          D.places.functions l s, L = (D.stableSpan l s hV hp c B).comp Q ∧
        ∀ x, D.rowValues (I := fun _ => ζ.RegularStableClass V)
          (regularRows C r) l s (Q x) = Y x := by
  intro Y
  obtain ⟨P, hP, _⟩ := LeviEpsilon.unstable.{u,u,u,0,r,k,e,z}
    (projectedTests C r) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J b
    (fun i x => D.rowCompact_lift (I := fun _ => ζ.RegularStableClass V)
      (regularRows C r) i (hb i x)) σ q hq d hk
    (fun v x => D.rowProjected_lift (I := fun _ => ζ.RegularStableClass V)
      l s (regularRows C r) v (hd' v x))
  exact stable_output l s hp c N C r hd a hr Y P hP

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
