import Langlands.Stabilization.Geometric.LeviTransferProducts
import Langlands.Stabilization.Geometric.LeviGermProducts
import Langlands.Stabilization.Geometric.LeviOrbitalFactors

/-! # Ordinary and stable products of Levi tests on the height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical

universe u r s t b e k l

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {I : V → Type r} {J : V → Type s} {K : V → Type t} {v : V}

/-- Action of a family of finite transfer rows on coordinate values. -/
def actRows {A B : Type*} (d : B → A →₀ ℂ) : (A → ℂ) →ₗ[ℂ] (B → ℂ) :=
  LinearMap.pi fun j => ∑ i ∈ (d j).support, d j i • (LinearMap.proj i)

theorem actRows_apply {A B : Type*} (d : B → A →₀ ℂ) (z : A → ℂ) (j : B) :
    actRows d z j = Finsupp.linearCombination ℂ z (d j) := by
  simp only [actRows, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Finsupp.linearCombination_apply, Finsupp.sum]

/-- Simultaneously preserve the finitely many old coordinates occurring
in all the requested new coordinates. -/
theorem HeightDomainCut.actRows {A B H : Type*} [AddCommGroup H] [Module ℂ H]
    {r : H →ₗ[ℂ] (W.Domain V → ℂ)} {o : H →ₗ[ℂ] (A → ℂ)} {C : Submodule ℂ H}
    (h : HeightDomainCut W V r o C) (d : B → A →₀ ℂ) :
    HeightDomainCut W V r ((actRows d).comp o) C := by
  intro f S hS U hU
  let U' := ⋃ j ∈ U, ((d j).support : Set A)
  have hU' : U'.Finite := hU.biUnion fun j _ => (d j).support.finite_toSet
  obtain ⟨g, hg, he, hs, hu⟩ := h f S hS U' hU'
  refine ⟨g, hg, he, hs, fun j hj => ?_⟩
  simp only [LinearMap.comp_apply, actRows_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (d j i • ·) (hu (Set.mem_iUnion₂.mpr ⟨j, hj, hi⟩))

namespace HeightDomainProducts

variable (P : HeightDomainProducts T I v)

/-- Change the local coordinates by finite rows, retaining the tests,
the cuspidal subspaces and their product map. -/
def mapRows (d : ∀ w, K w → I w →₀ ℂ) : HeightDomainProducts T K v where
  H := P.H
  cusp := P.cusp
  r := P.r
  o w := (actRows (d w)).comp (P.o w)
  C := P.C
  cut := P.cut.actRows (d v)
  support := P.support
  compactMem := P.compactMem

@[simp] theorem tests_mapRows (d : ∀ w, K w → I w →₀ ℂ) : (P.mapRows d).tests = P.tests := rfl

/-- Check invariant products separately on orbital and nonorbital indices.
For a nonorbital index the required identification is with a distribution
on the germ of the family of normalized ordinary integrals. -/
theorem invariant_of_germs (loc : D.Γ → ∀ w, I w)
    (orb : ∀ c, P.OrbitModel D c (loc (D.orbital c)))
    (sing : ∀ γ, γ ∉ D.Γorb → ∃ R : HeightGerm.{u,b,e} W V,
      Nonempty (R.Realization P (loc γ)) ∧
      Set.EqOn (D.invariant γ) (R.form T) (Submodule.span ℂ (Set.range P.tests.prod))) :
    P.CompactFactors loc D.invariant := by
  intro f hf γ
  by_cases h : γ ∈ D.Γorb
  · obtain ⟨c, rfl⟩ := h
    exact (orb c).compact f hf
  obtain ⟨R, ⟨U⟩, he⟩ := sing γ h
  refine Eq.trans (he (show (⟨_, P.compactMem f hf⟩ : T.space) ∈
    Submodule.span ℂ (Set.range P.tests.prod) from Submodule.subset_span ⟨f, rfl⟩)) ?_
  exact U.compact f hf

variable (A : D.AmbientProducts I J)

/-- Transfer on the extended basis or any specified subset of it. -/
theorem transferred {B : Type*} (δ : B → D.ΔE) (loc : B → ∀ w, K w)
    (j : ∀ w, K w → J w) (hj : ∀ a w, j w (loc a w) = A.locE (δ a) w)
    (h : P.CompactFactors A.loc D.invariant) :
    (P.mapRows (fun w => A.row w ∘ j w)).CompactFactors loc (fun a => D.endoscopic (δ a)) := by
  intro f hf a
  refine (A.endoscopic (δ a) _ (fun w => P.o w (f w)) (fun γ _ => h f hf γ)).trans ?_
  refine Finset.prod_congr rfl fun w _ => ?_
  change _ = actRows (A.row w ∘ j w) (P.o w (f w)) (loc a w)
  rw [actRows_apply, Function.comp_apply, hj]

theorem stable (h : P.CompactFactors A.loc D.invariant) :
    (P.mapRows A.row).CompactFactors (fun δ : ↥D.Δ => A.locE δ.val)
      (fun δ => D.endoscopic δ.val) :=
  P.transferred A Subtype.val (fun δ : ↥D.Δ => A.locE δ.val) (fun _ => id)
    (fun _ _ => rfl) h

end HeightDomainProducts

namespace EpsilonData

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s₀ : Finset V} {U : ∀ i, Submodule ℂ (H i)}
    (E : EpsilonData s₀ U ↥D.Δ) (C : ∀ i, Submodule ℂ (H i))
    (P : ∀ v : s₀, HeightDomainProducts T I v.val) (A : D.AmbientProducts I J)

/-- Stable local lifts with the same product tests as on the invariant side. -/
def stableLiftsOfRows (j : ∀ w, E.Γ w → J w)
    (hj : ∀ a w, j w (E.loc a w) = A.locE a.val w)
    (h : ∀ v, (P v).CompactFactors A.loc D.invariant)
    (ordinary : ∀ (v : s₀) i, i ≠ v.val →
      OrbitalCoordinate.{b,e} (C i) ((P v).cusp i) (E.b i)
        ((actRows (A.row i ∘ j i)).comp ((P v).o i)))
    (weighted : ∀ v : s₀,
      OrbitalCoordinate.{k,l} ((C v).comap (U v).subtype) ((P v).cusp v) (E.a v)
        ((actRows (A.row v ∘ j v)).comp ((P v).o v))) :
    E.LocalLifts C (fun v => (P v).tests) (fun a => D.endoscopic a.val) :=
  E.localLiftsOfCoordinates C (fun v => (P v).mapRows (fun w => A.row w ∘ j w)) _
    (fun v => (P v).transferred A Subtype.val E.loc j hj (h v)) ordinary weighted

end EpsilonData

end Langlands.Stabilization.Geometric
