import Langlands.Stabilization.Geometric.LeviProjectionTable

/-! The auxiliary and principal maps on joint stable projections. -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u w k e r z t
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (P : HaarFamily W V) (h : D.CoversRegular)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

variable {X : Type k} [AddCommGroup X] [Module ℂ X]

/-- Prescribed regular values on the joint height domain, in the product normalization. -/
def Values (hw : P.OnLifts N) (E : X →ₗ[ℂ] stableTarget B)
    (Y : X →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ)) : Prop :=
  ∀ x r, Joint r → P.table h N hw (E x) r = Y x r

theorem unique {E E' : X →ₗ[ℂ] stableTarget B}
    {Y : X →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ)}
    (he : P.Values h N hw E Y) (he' : P.Values h N hw E' Y) : E = E' := by
  apply LinearMap.ext
  intro x
  apply scaledRead_injective N (P.multiplier h N hw)
  funext δ
  rw [← P.table_components h N hw,← P.table_components h N hw,
    he x _ (joint_components δ),he' x _ (joint_components δ)]

theorem realization (Y : X →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ))
    (Q : X →ₗ[ℂ] D.places.functions l s)
    (hQ : ∀ x, D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s (Q x) = Y x) :
    ∃! E : X →ₗ[ℂ] stableTarget B, P.Values h N hw E Y ∧
      ∃ A : X →ₗ[ℂ] D.places.functions l s, E = (D.stableSpan l s hV hp c B).comp A ∧
        ∀ x, D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s (A x) = Y x := by
  have he : P.Values h N hw ((D.stableSpan l s hV hp c B).comp Q) Y :=
    fun x r hr => (P.table_span h N hw l s hp c (Q x) r hr).trans (congrFun (hQ x) r)
  exact ⟨_,⟨he,Q,rfl,hQ⟩,fun _ he' => P.unique h N hw he'.1 he⟩

variable (L : ∀ i, Filter (StableProjection ζ V i))
    {Γ : V → Type t} (A : ∀ i, (P.projectionTests h i).Q →ₗ[ℂ] (Γ i → ℂ))
    (j : ∀ i, Γ i)
    (hg : ∀ i, (LinearMap.proj (j i)).comp (A i) ∈ geometricAt (P.projectionTests h i) (L i))
    (hl : ∀ᶠ r in Filter.pi L, Joint r)

include hl in
theorem germ {E : X →ₗ[ℂ] stableTarget B}
    {Y : X →ₗ[ℂ] ((∀ i, StableProjection ζ V i) → ℂ)}
    (he : P.Values h N hw E Y) (x : X) :
    P.projectionGerm h N hw L A j hg (E x) =
      measured (P.projectionTests h) L A j hg (toGerm (Filter.pi L) (Y x)) :=
  congrArg (measured (P.projectionTests h) L A j hg)
    (Germ.coe_eq.mpr (hl.mono fun r hr => he x r hr))
variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))
    (b : ∀ i, H i →ₗ[ℂ] (P.projectionTests h i).Q)
    (hb : ∀ i x, D.rowCompact (I := StableProjection ζ V) (P.projectionRows h) i (b i x))

include hb in
theorem auxiliary (d : ∀ v : s, J v →ₗ[ℂ] (P.projectionTests h v).Q)
    (hd : ∀ (v : s) x, D.rowProjected (I := StableProjection ζ V)
      l (P.projectionRows h) v (d v x)) :
    let Y := R.epsilon s J (fun v => (regularValues (P.projectionTests h v)).comp (d v))
      (fun i => (regularValues (P.projectionTests h i)).comp (b i))
    ∃! E : globalZero p Set.univ J →ₗ[ℂ] stableTarget B, P.Values h N hw E Y ∧
      ∃ Q : globalZero p Set.univ J →ₗ[ℂ] D.places.functions l s,
        E = (D.stableSpan l s hV hp c B).comp Q ∧
        ∀ x, D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s (Q x) = Y x := by
  intro Y
  obtain ⟨Q,hQ,_⟩ := LeviEpsilon.epsilon.{u,u,u,0,r,k,e}
    (P.projectionTests h) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J d b
    (fun i x => D.rowCompact_lift (I := StableProjection ζ V)
      (P.projectionRows h) i (hb i x))
    (fun v x => D.rowProjected_lift (I := StableProjection ζ V)
      l s (P.projectionRows h) v (hd v x))
  exact P.realization h N hw l s hp c Y Q hQ

include hb in
theorem principal {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ]
      (P.projectionTests h v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (hd : ∀ (v : s) x, D.rowProjected (I := StableProjection ζ V)
      l (P.projectionRows h) v (d v x)) :
    let Y := R.unstableEpsilon s J
      (fun i => (regularValues (P.projectionTests h i)).comp (b i)) σ q
      (fun v => (regularValues (P.projectionTests h v)).comp (d v))
    ∃! E : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] stableTarget B,
      P.Values h N hw E Y ∧
      ∃ Q : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
          D.places.functions l s, E = (D.stableSpan l s hV hp c B).comp Q ∧
        ∀ x, D.rowValues (I := StableProjection ζ V) (P.projectionRows h) l s (Q x) = Y x := by
  intro Y
  obtain ⟨Q,hQ,_⟩ := LeviEpsilon.unstable.{u,u,u,0,r,k,e,z}
    (P.projectionTests h) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary R J b
    (fun i x => D.rowCompact_lift (I := StableProjection ζ V)
      (P.projectionRows h) i (hb i x)) σ q hq d hk
    (fun v x => D.rowProjected_lift (I := StableProjection ζ V)
      l s (P.projectionRows h) v (hd v x))
  exact P.realization h N hw l s hp c Y Q hQ

include hl in
theorem auxiliary_germ (d : ∀ v : s, J v →ₗ[ℂ] (P.projectionTests h v).Q)
    {E : globalZero p Set.univ J →ₗ[ℂ] stableTarget B}
    (he : P.Values h N hw E (R.epsilon s J
      (fun v => (regularValues (P.projectionTests h v)).comp (d v))
      (fun i => (regularValues (P.projectionTests h i)).comp (b i))))
    (x : globalZero p Set.univ J) :
    P.projectionGerm h N hw L A j hg (E x) =
      R.epsilon s J (fun v => (A v).comp (d v)) (fun i => (A i).comp (b i)) x j :=
  (P.germ h N hw L A j hg hl he x).trans
    (measured_epsilon (P.projectionTests h) L A j hg s R J d b x)

include hl in
theorem principal_germ {S : V → Type z} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (d : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ]
      (P.projectionTests h v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    {E : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] stableTarget B}
    (he : P.Values h N hw E (R.unstableEpsilon s J
      (fun i => (regularValues (P.projectionTests h i)).comp (b i)) σ q
      (fun v => (regularValues (P.projectionTests h v)).comp (d v))))
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    P.projectionGerm h N hw L A j hg (E x) =
      R.unstableEpsilon s J (fun i => (A i).comp (b i)) σ q
        (fun v => (A v).comp (d v)) x j :=
  (P.germ h N hw L A j hg hl he x).trans
    (measured_unstable (P.projectionTests h) L A j hg s R J b σ q hq d hk x)

end Langlands.Stabilization.Geometric.HaarFamily
