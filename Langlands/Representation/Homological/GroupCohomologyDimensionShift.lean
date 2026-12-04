import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Group cohomology computed by acyclic resolutions -/

noncomputable section

set_option autoImplicit false

namespace Langlands

open CategoryTheory CategoryTheory.Limits groupCohomology

variable {k G : Type} [CommRing k] [Group G]

/-- A retract of coinduction from the trivial subgroup is acyclic in positive degrees. -/
theorem groupCohomology_isZero_succ_of_coinduced_retract {A : Rep k G} (B : Rep k (⊥ : Subgroup G))
    (j : A ⟶ Rep.coind (⊥ : Subgroup G).subtype B)
    (p : Rep.coind (⊥ : Subgroup G).subtype B ⟶ A) (hjp : j ≫ p = 𝟙 A) (n : ℕ) :
    IsZero (groupCohomology A (n + 1)) := by
  let H := groupCohomology.functor k G (n + 1)
  have hz : IsZero (H.obj (Rep.coind (⊥ : Subgroup G).subtype B)) :=
    (isZero_groupCohomology_succ_of_subsingleton B n).of_iso (coindIso B (n + 1))
  refine (IsZero.iff_id_eq_zero _).2 ?_
  calc
    𝟙 (H.obj A) = H.map (j ≫ p) := by rw [hjp, H.map_id]
    _ = H.map j ≫ H.map p := H.map_comp j p
    _ = 0 := by rw [hz.eq_of_tgt (H.map j) 0, zero_comp]

variable {X : ShortComplex (Rep k G)}

/-- For a short exact sequence whose middle term is acyclic in degree one, `H¹` of its
first term is the cokernel of the map of invariants from the middle to the last term. -/
def groupCohomologyH1EquivInvariantQuotient (hX : X.ShortExact)
    (hz : IsZero (groupCohomology X.X₂ 1)) :
    groupCohomology X.X₁ 1 ≃ₗ[k]
      X.X₃.ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor k G).map X.g).hom := by
  let D := groupCohomology.δ hX 0 1 rfl
  let e₂ := H0Iso X.X₂
  let e₃ := H0Iso X.X₃
  let g := groupCohomology.map (MonoidHom.id G) X.g 0
  let g₀ := (Rep.invariantsFunctor k G).map X.g
  let L : X.X₃.ρ.invariants →ₗ[k] groupCohomology X.X₁ 1 := (e₃.inv ≫ D).hom
  have hD : Epi D := epi_δ_of_isZero hX 0 hz
  letI : Epi D := hD
  have hsurj : Function.Surjective L := (ModuleCat.epi_iff_surjective (e₃.inv ≫ D)).mp inferInstance
  have hg (x : groupCohomology X.X₂ 0) : e₃.hom (g x) = g₀ (e₂.hom x) := by
    have he := groupCohomology.map_id_comp_H0Iso_hom X.g
    exact congrArg (fun a : groupCohomology X.X₂ 0 ⟶ ModuleCat.of k X.X₃.ρ.invariants => a x) he
  have hex : LinearMap.range g.hom = LinearMap.ker D.hom :=
    (groupCohomology.mapShortComplex₃_exact hX (rfl : 0 + 1 = 1)).moduleCat_range_eq_ker
  have hker : LinearMap.ker L = LinearMap.range g₀.hom := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change D (e₃.inv x) = 0 ↔ ∃ z, g₀ z = x
    constructor
    · intro hx
      have hx' : e₃.inv x ∈ LinearMap.range g.hom := by
        rw [hex, LinearMap.mem_ker]; exact hx
      obtain ⟨y, hy⟩ := hx'
      refine ⟨e₂.hom y, ?_⟩
      rw [← hg, show g y = e₃.inv x from hy]
      simp
    · rintro ⟨z, rfl⟩
      have hy : g (e₂.inv z) ∈ LinearMap.ker D.hom := by
        rw [← hex]
        exact ⟨e₂.inv z, rfl⟩
      rw [LinearMap.mem_ker] at hy
      have he : e₃.hom (g (e₂.inv z)) = g₀ z := by rw [hg]; simp
      rw [← he]
      simpa using hy
  exact (L.quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)

variable (Z C : ℕ → Rep k G) (ι : ∀ i, Z i ⟶ C i) (d : ∀ i, C i ⟶ Z (i + 1))
  (hcomp : ∀ i, ι i ≫ d i = 0)

/-- In a sequence of short exact complexes `Zⁱ ⟶ Cⁱ ⟶ Zⁱ⁺¹` with acyclic middle
terms, positive-degree group cohomology of `Z⁰` is the quotient of invariant cocycles
by the image of the preceding invariants. -/
theorem nonempty_groupCohomologyEquivInvariantResolution
    (hX : ∀ i, (ShortComplex.mk (ι i) (d i) (hcomp i)).ShortExact)
    (hz : ∀ i n, IsZero (groupCohomology (C i) (n + 1))) (q : ℕ) :
    Nonempty (groupCohomology (Z 0) (q + 1) ≃ₗ[k]
      (Z (q + 1)).ρ.invariants ⧸ LinearMap.range ((Rep.invariantsFunctor k G).map (d q)).hom) := by
  have hStep : ∀ j i : ℕ, Nonempty (groupCohomology (Z i) (j + 1) ≃ₗ[k]
      groupCohomology (Z (i + j)) 1) := by
    intro j
    induction j with
    | zero => intro i; exact ⟨LinearEquiv.refl _ _⟩
    | succ j ih =>
      intro i
      have := groupCohomology.isIso_δ_of_isZero (hX i) (j + 1) (hz i j) (hz i (j + 1))
      obtain ⟨e⟩ := ih (i + 1)
      let he := (asIso (groupCohomology.δ (hX i) (j + 1) (j + 1 + 1) rfl)).toLinearEquiv
      rw [show i + 1 + j = i + (j + 1) by omega] at e
      exact ⟨he.symm.trans e⟩
  obtain ⟨e⟩ := hStep q 0
  rw [Nat.zero_add] at e
  exact ⟨e.trans (groupCohomologyH1EquivInvariantQuotient (hX q) (hz q 0))⟩

end Langlands
