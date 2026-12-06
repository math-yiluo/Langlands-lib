import Langlands.Analysis.CechGroupCohomology
import Langlands.Analysis.ConvexCoverCechRationalExact
import Langlands.Representation.Homological.GroupCohomologyInvariantResolution

/-! # Naturality of the equivariant Čech comparison -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

open CategoryTheory groupCohomology

variable {k G : Type} [Field k] [Group G]
variable {X : Type*} {U : G → Set X} (hU : IsCechTranslationInvariant U)

/-- The sequence of Čech cocycle and cochain representations is an acyclic
resolution when the augmented Čech complex is exact. -/
def cechInvariantResolution (A : Rep k G) (hA : CechCoefficientsExact U A) :
    GroupCohomologyInvariantResolution k G where
  cycles p := Rep.of (cechCocycleRep hU k A.ρ p)
  terms p := Rep.of (cechCochainRep hU k A.ρ p)
  inclusion p := cechCocycleInclusion hU k A.ρ p
  differential p := cechDifferentialHom hU k A.ρ p
  zero p := cechCocycleInclusion_comp_cechDifferentialHom hU k A.ρ p
  shortExact p := cechResolution_shortExact hU k A.ρ p (hA.2 p)
  acyclic p q := groupCohomology_isZero_cechCochainRep hU k A.ρ p q

variable {A B : Rep k G}

/-- Apply a coefficient map to each value of a Čech cochain. -/
def cechCochainMap (f : A ⟶ B) (p : ℕ) :
    Rep.of (cechCochainRep hU k A.ρ p) ⟶ Rep.of (cechCochainRep hU k B.ρ p) :=
  Rep.ofHom ((f.hom.toLinearMap.compLeft (CechSimplex U p)).intertwiningMap_of_isIntertwiningMap
    _ _ fun g c => funext fun σ => Rep.hom_comm_apply f g (c (σ.translate hU g⁻¹)))

/-- Apply a coefficient map to each value of a Čech cocycle. -/
def cechCocycleMap (f : A ⟶ B) (p : ℕ) :
    Rep.of (cechCocycleRep hU k A.ρ p) ⟶ Rep.of (cechCocycleRep hU k B.ρ p) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (((cechCochainMap hU f p).hom.toLinearMap.comp (cechCocycles U k A p).subtype).codRestrict
      (cechCocycles U k B p) fun c => by
        apply mem_cechCocycles.mpr
        change cechDifferential U B p (f.hom.toLinearMap.toAddMonoidHom ∘ c.val) = 0
        rw [cechDifferential_comp_addHom f.hom.toLinearMap.toAddMonoidHom,
          mem_cechCocycles.mp c.property]
        funext σ
        exact f.hom.map_zero)
    fun g c => Subtype.ext (Rep.hom_comm_apply (cechCochainMap hU f p) g c.val))

@[simp]
theorem cechCocycleMap_apply (f : A ⟶ B) (p : ℕ)
    (c : cechCocycles U k A p) (σ : CechSimplex U p) :
    ((cechCocycleMap hU f p).hom c).val σ = f.hom (c.val σ) := rfl

private def cechShortComplexMap (hA : CechCoefficientsExact U A) (hB : CechCoefficientsExact U B)
    (f : A ⟶ B) (p : ℕ) :
    (cechInvariantResolution hU A hA).shortComplex p ⟶
      (cechInvariantResolution hU B hB).shortComplex p where
  τ₁ := cechCocycleMap hU f p
  τ₂ := cechCochainMap hU f p
  τ₃ := cechCocycleMap hU f (p + 1)
  comm₁₂ := rfl
  comm₂₃ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact cechDifferential_comp_addHom f.hom.toLinearMap.toAddMonoidHom p c

variable (hne : (U 1).Nonempty)

/-- The map from invariant Čech cocycles to group cohomology uses connecting
maps of the acyclic Čech resolution and identifies the initial cycles with
the coefficient representation. -/
def cechCohomologyComparison (A : Rep k G) (hA : CechCoefficientsExact U A) (q : ℕ) :
    (Rep.invariantsFunctor k G).obj (Rep.of (cechCocycleRep hU k A.ρ q)) ⟶
      groupCohomology A q :=
  (cechInvariantResolution hU A hA).invariantsToGroupCohomology q 0 q (Nat.zero_add _) ≫
    (groupCohomology.functor k G q).map (cechConstantIso hU k A.ρ hne hA.1).inv

theorem epi_cechCohomologyComparison (A : Rep k G) (hA : CechCoefficientsExact U A) (q : ℕ) :
    Epi (cechCohomologyComparison hU hne A hA q) := by
  let := (cechInvariantResolution hU A hA).epi_invariantsToGroupCohomology q 0 q (Nat.zero_add _)
  unfold cechCohomologyComparison
  infer_instance

/-- The Čech comparison commutes with maps of coefficient representations. -/
theorem cechCohomologyComparison_natural (hA : CechCoefficientsExact U A)
    (hB : CechCoefficientsExact U B) (f : A ⟶ B) (q : ℕ) :
    cechCohomologyComparison hU hne A hA q ≫ (groupCohomology.functor k G q).map f =
      (Rep.invariantsFunctor k G).map (cechCocycleMap hU f q) ≫
        cechCohomologyComparison hU hne B hB q := by
  let eA := cechConstantIso hU k A.ρ hne hA.1
  let eB := cechConstantIso hU k B.ρ hne hB.1
  have hconst : f ≫ eB.hom = eA.hom ≫ cechCocycleMap hU f 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext σ
    rfl
  have hconst' : eA.inv ≫ f = cechCocycleMap hU f 0 ≫ eB.inv := by
    apply (cancel_mono eB.hom).mp
    rw [Category.assoc, hconst, ← Category.assoc, eA.inv_hom_id, Category.id_comp,
      Category.assoc, eB.inv_hom_id, Category.comp_id]
  let H := groupCohomology.functor k G q
  let a := (cechInvariantResolution hU A hA).invariantsToGroupCohomology q 0 q (Nat.zero_add _)
  let b := (cechInvariantResolution hU B hB).invariantsToGroupCohomology q 0 q (Nat.zero_add _)
  have hmap : a ≫ H.map (cechCocycleMap hU f 0) =
      (Rep.invariantsFunctor k G).map (cechCocycleMap hU f q) ≫ b :=
    (cechInvariantResolution hU A hA).invariantsToGroupCohomology_natural
      (cechShortComplexMap hU hA hB f) (fun _ => rfl) q 0 q (Nat.zero_add _)
  change (a ≫ H.map eA.inv) ≫ H.map f =
    (Rep.invariantsFunctor k G).map (cechCocycleMap hU f q) ≫ b ≫ H.map eB.inv
  rw [Category.assoc, ← H.map_comp, hconst', H.map_comp, ← Category.assoc, hmap, Category.assoc]

end Langlands.Analysis
