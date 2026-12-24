import Langlands.Stabilization.Geometric.LeviProductHecke

/-! # Simultaneous compact cuts on the localized components -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Set
open scoped Classical CategoryTheory.MonObj Pointwise

universe u t b s

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology

/-- Restriction to a subspace whose membership is inherited when the support
of the representative shrinks. -/
theorem CompactOrbitalCut.restrict {L : Type*} [Group L] [TopologicalSpace L]
    {Z : Subgroup L} {H A : Type*} [AddCommGroup H] [Module ℂ H]
    {r : H →ₗ[ℂ] (L → ℂ)} {o : H →ₗ[ℂ] (A → ℂ)} {C : Submodule ℂ H}
    (h : CompactOrbitalCut Z r o C) (B : Submodule ℂ H)
    (hb : ∀ f ∈ B, ∀ g, Function.support (r g) ⊆ Function.support (r f) → g ∈ B) :
    CompactOrbitalCut Z (r.comp B.subtype) (o.comp B.subtype) (C.comap B.subtype) := by
  intro f K hK U hU
  obtain ⟨g, hg, he, hs, ho⟩ := h f.val K hK U hU
  exact ⟨⟨g, hb _ f.property _ hs⟩, hg, he, hs, ho⟩

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {v : V}

/-- Component spaces and their compact replacement properties on the
local Levi. Each component uses the image of the same local central torus. -/
structure LeviComponentCuts (W : GlobalCentralTorus M) (v : V) where
  H : (M.localGroup v.val).Index → Type t
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module ℂ (H i)]
  A : (M.localGroup v.val).Index → Type b
  r : ∀ i, H i →ₗ[ℂ] (((M.localGroup v.val).component i).points → ℂ)
  o : ∀ i, H i →ₗ[ℂ] (A i → ℂ)
  C : ∀ i, Submodule ℂ (H i)
  cut : ∀ i, CompactOrbitalCut (rationalPoints.map ((W.localTorus v.val).embed i)).range
    (r i) (o i) (C i)

namespace LeviComponentCuts

attribute [instance] LeviComponentCuts.add LeviComponentCuts.mod

variable (D : LeviComponentCuts W v) {Γ : Type s}

/-- Componentwise compact subspace. -/
def compact : Submodule ℂ (∀ i, D.H i) := Submodule.pi Set.univ D.C

/-- Local representative as a function on the disjoint union. -/
def representative : (∀ i, D.H i) →ₗ[ℂ] ((M.localGroup v.val).toMultipleGroup.points → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj x.2).comp ((D.r x.1).comp (LinearMap.proj x.1))

/-- Each orbital coordinate can involve finitely many component distributions. -/
def orbital (d : Γ → (Σ i, D.A i) →₀ ℂ) : (∀ i, D.H i) →ₗ[ℂ] (Γ → ℂ) :=
  LinearMap.pi fun q => ∑ a ∈ (d q).support, d q a •
    (LinearMap.proj a.2).comp ((D.o a.1).comp (LinearMap.proj a.1))

/-- Pull the representative back to the central height domain. -/
def onDomain : (∀ i, D.H i) →ₗ[ℂ] (W.Domain V → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj ⟨x.1 v, x.2.val v⟩).comp D.representative

private theorem simultaneous (d : Γ → (Σ i, D.A i) →₀ ℂ) (f : ∀ i, D.H i)
    (K : Set (M.localGroup v.val).toMultipleGroup.points) (hK : IsCompact K)
    (U : Set Γ) (hU : U.Finite) :
    ∃ g ∈ D.compact,
      (∀ i (x : ((M.localGroup v.val).component i).points), ⟨i, x⟩ ∈ K →
        ∀ z : W.LocalPoints v.val, D.r i (g i) (rationalPoints.map ((W.localTorus v.val).embed i) z * x) =
          D.r i (f i) (rationalPoints.map ((W.localTorus v.val).embed i) z * x)) ∧
      Function.support (D.representative g) ⊆ Function.support (D.representative f) ∧
      EqOn (D.orbital d g) (D.orbital d f) U := by
  let T := ⋃ q ∈ U, ((d q).support : Set (Σ i, D.A i))
  have hT : T.Finite := hU.biUnion (fun q _ => (d q).support.finite_toSet)
  have hKi (i : (M.localGroup v.val).Index) :
      IsCompact ((Sigma.mk i : _ → (M.localGroup v.val).toMultipleGroup.points) ⁻¹' K) :=
    (Topology.IsClosedEmbedding.sigmaMk (i := i)
      (σ := fun j => ((M.localGroup v.val).component j).points)).isCompact_preimage hK
  have hTi (i : (M.localGroup v.val).Index) :
      ((Sigma.mk i : D.A i → Σ j, D.A j) ⁻¹' T).Finite :=
    hT.preimage (sigma_mk_injective.injOn)
  choose g hg he hs ho using fun i => D.cut i (f i) _ (hKi i) _ (hTi i)
  refine ⟨g, fun i _ => hg i, ?_, ?_, ?_⟩
  · intro i x hx z
    exact he i ⟨_, ⟨z, rfl⟩, x, hx, rfl⟩
  · rintro ⟨i, x⟩ hx
    exact hs i (show x ∈ Function.support (D.r i (g i)) from hx)
  · intro q hq
    simp only [orbital, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact congrArg (d q a • ·) (ho a.1 (show a.2 ∈ Sigma.mk a.1 ⁻¹' T from
      Set.mem_iUnion₂.mpr ⟨q, hq, ha⟩))

/-- A compact cut preserving the requested orbital sums and every central
translate of the given compact set on the global height domain. -/
theorem heightDomainCut (d : Γ → (Σ i, D.A i) →₀ ℂ) :
    HeightDomainCut W V D.onDomain (D.orbital d) D.compact := by
  intro f K hK U hU
  let ρ : W.Domain V → (M.localGroup v.val).toMultipleGroup.points :=
    fun x => ⟨x.1 v, x.2.val v⟩
  have hc : Continuous ρ := continuous_sigma fun j =>
    continuous_sigmaMk.comp ((continuous_apply v).comp continuous_subtype_val)
  obtain ⟨g, hg, he, hs, ho⟩ := D.simultaneous d f _ (hK.image hc) U hU
  refine ⟨g, hg, ?_, fun x hx => hs (show ρ x ∈ Function.support (D.representative g) from hx), ho⟩
  intro x y hy z hx
  let q : M.Points V → (M.localGroup v.val).toMultipleGroup.points := fun a => ⟨a.1 v, a.2 v⟩
  change D.representative g (q (forgetHeight W V x)) = D.representative f (q (forgetHeight W V x))
  rw [hx]
  exact he (y.1 v) (y.2.val v) ⟨y, hy, rfl⟩ (z v)

theorem heckeFactor {ζ : W.Character} (K : ArchCompact W V) (hv : v.val.isRight)
    (hl : ∀ i, ∀ f ∈ D.C i, IsLocallyConstant (D.r i f))
    (hz : ∀ i, ∀ f ∈ D.C i, ∀ x (z : W.LocalPoints v.val),
      D.r i f (rationalPoints.map ((W.localTorus v.val).embed i) z * x) =
        (ζ.localCharacter v.val z : ℂ)⁻¹ * D.r i f x)
    (f : ∀ i, D.H i) (hf : f ∈ D.compact) : HeckeFactor ζ K v (D.representative f) := by
  refine ⟨fun i x z => hz i (f i) (hf i (mem_univ i)) x z, ?_, ?_⟩
  · rcases v with ⟨a | a, ha⟩
    · contradiction
    · exact fun i x => (hl i (f i) (hf i (mem_univ i))).eventually_eq x
  · rcases v with ⟨a | a, ha⟩
    · contradiction
    · intro h
      contradiction

/-- Use the component decomposition at the distinguished place and ordinary
Hecke factors elsewhere to build the product family on the height domain. -/
def products {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {m : GlobalLeviEmbedding M G}
    {ζ : W.Character} {K : ArchCompact W V} {Λ : V → Type*}
    {H : V → Type*} [∀ w, AddCommGroup (H w)] [∀ w, Module ℂ (H w)]
    {r : ∀ w : V, H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)}
    (h : LeviProductBounds m W v r) (c : m.Center Z W)
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hW : ∀ j z, W.embedAt V j z ∈ W.domain V j)
    (cusp : ∀ w, Submodule ℂ (H w)) (o : ∀ w, H w →ₗ[ℂ] (Λ w → ℂ))
    (e : H v ≃ₗ[ℂ] (∀ i, D.H i)) (d : Λ v → (Σ i, D.A i) →₀ ℂ)
    (hr : r v = D.representative.comp e.toLinearMap)
    (ho : o v = (D.orbital d).comp e.toLinearMap)
    (hl : ∀ i, ∀ f ∈ D.C i, IsLocallyConstant (D.r i f))
    (hz : ∀ i, ∀ f ∈ D.C i, ∀ x (z : W.LocalPoints v.val),
      D.r i f (rationalPoints.map ((W.localTorus v.val).embed i) z * x) =
        (ζ.localCharacter v.val z : ℂ)⁻¹ * D.r i f x)
    (hother : ∀ w, w ≠ v → ∀ f, HeckeFactor ζ K w (r w f)) :
    HeightDomainProducts (hecke ζ V harch hW K) Λ v := by
  refine h.heightDomainProducts c harch hW cusp o (D.compact.comap e.toLinearMap) ?_ ?_ hother
  · rw [hr, ho]
    intro f B hB U hU
    obtain ⟨g, hg, he, hs, ha⟩ := D.heightDomainCut d (e f) B hB U hU
    obtain ⟨g', rfl⟩ := e.surjective g
    exact ⟨g', hg, he, hs, ha⟩
  · intro f hf
    rw [hr]
    obtain ⟨i⟩ := M.nonempty
    have hv := ((mem_geometricPlaces V (m.map i) v.val).mp
      (Finset.mem_filter.mp (h.place i)).2).2.1
    exact D.heckeFactor K hv hl hz (e f) hf

end LeviComponentCuts

end Langlands.Stabilization.Geometric
