import Langlands.Stabilization.Geometric.HeckeTests
import Langlands.Stabilization.Geometric.UnipotentLocalization

/-! # Stable orbital sums and cuts on Hecke tests -/

noncomputable section

open Langlands.Global Langlands.GroupScheme CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-- The stable clopen indicators required for localization preserve the Hecke space. -/
theorem GeometricTests.hecke_stableCutoffs (ζ : Z.Character) (S : Finset (Place F))
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (hZ : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (K : ArchCompact Z S)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S) :
    (hecke ζ S harch hZ K).StableCutoffs ⟨Sum.inr v, hv⟩ := by
  intro U hu f
  apply hecke_finiteCut ζ S harch hZ K v hv U hu.1 _ f
  intro i x t
  let y := rationalPoints.map ((Z.localTorus (.inr v)).embed i) t * x
  apply hu.2 ⟨i, y⟩ ⟨i, x⟩ t
  intro e _
  let a := 𝟙 (barSpec (AtPlace F (.inr v)))
  have eq (p : barSpec (AtPlace F (.inr v)) ⟶ ((G.localGroup (.inr v)).component i).G.X) :
      p = (e.ψ i i).toFun a p := ((e.ψ i i).toFun a).injective (e.comp i i i a p)
  have h (p : barSpec (AtPlace F (.inr v)) ⟶ ((G.localGroup (.inr v)).component i).G.X) :
      IsConj p ((e.ψ i i).toFun a p) := by
    rw [← eq p]
  exact h _

/-- Stable conjugacy of lifts up to multiplication by local points of the
central torus, tested at all places. -/
def GlobalCentralTorus.StableRelated (Z : GlobalCentralTorus G) {S : Finset (Place F)}
    (x y : G.Points S) : Prop :=
  ∀ w : S, ∃ t : Z.LocalPoints w.val,
    (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := x.1 w) (j := y.1 w) (x.2 w)
      (rationalPoints.map ((Z.localTorus w.val).embed (y.1 w)) t * y.2 w)

/-- Strong regularity in the quotient, expressed on lifts. Besides a torus
centralizer of the lift, require that no nonidentity geometric point of the
central torus translates the lift into its own geometric conjugacy class. -/
def GlobalCentralTorus.RegularModTorus (Z : GlobalCentralTorus G) {S : Finset (Place F)}
    (x : G.Points S) : Prop :=
  ∀ w : S, ((G.localGroup w.val).component (x.1 w)).StronglyRegular (x.2 w) ∧
    let a : barSpec (AtPlace F w.val) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F w.val)))) :=
      Over.homMk (barSpec (AtPlace F w.val)).hom
    ∀ t : barSpec (AtPlace F w.val) ⟶ (Z.localTorus w.val).Z.toGrp.X,
      IsConj (a ≫ x.2 w)
        ((t ≫ ((Z.localTorus w.val).embed (x.1 w)).hom.hom) * (a ≫ x.2 w)) → t = 1

/-- A strongly regular stable class in the orbital index set. Its elements
are all the compatible ordinary orbital classes in that stable class. -/
structure GlobalCentralTorus.Character.RegularStableClass (ζ : Z.Character)
    (S : Finset (Place F)) where
  orbits : Finset (ζ.OrbitalClass S)
  nonempty : orbits.Nonempty
  regular : ∀ c ∈ orbits, ∀ x ∈ c.val, Z.RegularModTorus x
  related : ∀ c ∈ orbits, ∀ x ∈ c.val, ∀ d ∈ orbits, ∀ y ∈ d.val, Z.StableRelated x y
  complete : ∀ c ∈ orbits, ∀ x ∈ c.val, ∀ d : ζ.OrbitalClass S, ∀ y ∈ d.val,
    Z.StableRelated x y → d ∈ orbits

namespace DistributionBasis

variable (D : DistributionBasis ζ S T)

/-- The basis-normalized stable orbital integral in STF I (1.6). -/
def regularStableSum (δ : ζ.RegularStableClass S) : T.space →ₗ[ℂ] ℂ :=
  ∑ c ∈ δ.orbits, D.invariant (D.orbital c)

/-- Tests vanishing on every strongly regular stable orbital integral. -/
def regularStableKernel : Submodule ℂ T.space :=
  ⨅ δ : ζ.RegularStableClass S, LinearMap.ker (D.regularStableSum δ)

theorem mem_regularStableKernel (f : T.space) :
    f ∈ D.regularStableKernel ↔ ∀ δ, D.regularStableSum δ f = 0 := by
  rw [regularStableKernel, Submodule.mem_iInf]
  rfl

/-- The regular orbital description of the stably null space gives the
single-class support property at any place of `S`. -/
theorem stableOrbitalKernels_of_regular (hD : D.stablyNull = D.regularStableKernel) (w : S) :
    D.StableOrbitalKernels w := by
  refine ⟨Set.range D.regularStableSum, ?_, ?_⟩
  · rintro _ ⟨δ, rfl⟩
    refine ⟨⋃ c ∈ δ.orbits, c.val, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨c, hc, hcx⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨d, hd, hdy⟩ := Set.mem_iUnion₂.mp hy
      exact δ.related c hc x hcx d hd y hdy w
    · intro f hf
      rw [regularStableSum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun c hc => D.orbitalSupport c f (hf.mono_right ?_)
      exact fun _ hx => Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩
  · intro f
    rw [hD, mem_regularStableKernel]
    exact ⟨fun h _ ⟨δ, he⟩ => he ▸ h δ, fun h δ => h _ ⟨δ, rfl⟩⟩

/-- Transport of ordinary orbital measures under rational central multiplication.
The ratio of basis normalizations is common to all members of one stable class. -/
def CompatibleOrbitalTranslation (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) : Prop :=
  ∀ (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
    ∃ (δ' : ζ.RegularStableClass S) (e : ↥δ.orbits ≃ ↥δ'.orbits) (a : ℂˣ),
      ∀ c : ↥δ.orbits,
        Q.translatePoint S z.val '' c.val.val = (e c).val.val ∧
        ∀ f : T.space, D.invariant (D.orbital c.val) (Q.translateTest T hT z f) =
          (a : ℂ) * D.invariant (D.orbital (e c).val) f

/-- Passage from the common normalization ratio on ordinary orbital integrals
within a stable class to central translation invariance of its common kernel. -/
theorem classTranslate_mem_stablyNull (hD : D.stablyNull = D.regularStableKernel)
    (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
    (hc : D.CompatibleOrbitalTranslation Q hT) (z : Q.BoundedQuotient Z S)
    (f : T.space) (hf : f ∈ D.stablyNull) : Q.classTranslate T hT z f ∈ D.stablyNull := by
  rw [hD, mem_regularStableKernel] at hf ⊢
  intro δ
  obtain ⟨δ', e, a, ha⟩ := hc (Quotient.out z) δ
  have h : D.regularStableSum δ (Q.classTranslate T hT z f) =
      (a : ℂ) * D.regularStableSum δ' f := by
    rw [regularStableSum, regularStableSum, LinearMap.sum_apply, LinearMap.sum_apply,
      ← Finset.sum_attach, ← Finset.sum_attach δ'.orbits, Finset.mul_sum]
    exact Fintype.sum_equiv e _ _ fun c => (ha c).2 f
  rw [h, hf δ', mul_zero]

end DistributionBasis

end Langlands.Stabilization.Geometric
