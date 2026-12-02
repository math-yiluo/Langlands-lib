import Langlands.Cohomology.Profinite.InflationRestriction.DegreeOne

/-!
# Locally constant crossed homomorphisms and the first cohomology

For a topological group `G` and a smooth representation `A`, a locally constant map
`f : G → A` with `f (g h) = f g + g · f h` (a crossed homomorphism) is a `1`-cocycle of the
complex `cochains A` of locally constant cochains. Its class vanishes exactly when
`f g = g · a - a` for some `a : A`. When `H¹(G, A) = 0`, every locally constant crossed
homomorphism is of this form. These facts follow from the formulas for the differentials
of `cochains A` in degrees zero and one.
-/

namespace Langlands.ProfiniteCohomology

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsSmoothRep A]

/-- A `1`-cocycle has zero class exactly when it is `g ↦ g · a - a` for some `a : A`. -/
theorem cohomologyπ_one_eq_zero_iff (z : cocycles A 1) :
    (cohomologyπ A 1).hom z = 0 ↔
      ∃ a : A, ∀ g : G, (((cochains A).iCycles 1).hom z).1 (fun _ => g) = A.ρ g a - a := by
  change ((cochains A).homologyπ (0 + 1)).hom z = 0 ↔ _
  rw [homologyπ_succ_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.1 Fin.elim0, fun g => ?_⟩
    have := congrArg (fun c : locallyConstantCochains A 1 => c.1 fun _ => g) hw
    exact this.symm.trans (cochains_d_zero_apply A w fun _ => g)
  · rintro ⟨a, ha⟩
    refine ⟨⟨fun _ => a, IsLocallyConstant.const _⟩, ?_⟩
    apply Subtype.ext
    funext x
    rw [cochains_d_zero_apply, fin_one_eq_const x]
    exact (ha (x 0)).symm

/-- A locally constant crossed homomorphism `f : G → A` is the evaluation of a `1`-cocycle. -/
theorem exists_cocycles_one_of_crossedHom (f : G → A) (hf : IsLocallyConstant f)
    (hmul : ∀ g h : G, f (g * h) = f g + A.ρ g (f h)) :
    ∃ z : cocycles A 1, ∀ g : G, (((cochains A).iCycles 1).hom z).1 (fun _ => g) = f g := by
  let c : locallyConstantCochains A 1 :=
    ⟨fun v => f (v 0), hf.comp_continuous (continuous_apply 0)⟩
  have hc : ((cochains A).d 1 2).hom c = 0 :=
    (cochains_d_one_eq_zero_iff A c).2 fun g h => hmul g h
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero (cochains A) 1 c hc
  refine ⟨z, fun g => ?_⟩
  rw [hz]

/-- **Crossed homomorphisms are principal when `H¹` vanishes.** If `H¹(G, A) = 0`, every
locally constant crossed homomorphism `f : G → A` is `g ↦ g · a - a` for some `a : A`. -/
theorem exists_eq_sub_of_crossedHom [Subsingleton (cohomology A 1)] (f : G → A)
    (hf : IsLocallyConstant f) (hmul : ∀ g h : G, f (g * h) = f g + A.ρ g (f h)) :
    ∃ a : A, ∀ g : G, f g = A.ρ g a - a := by
  obtain ⟨z, hz⟩ := exists_cocycles_one_of_crossedHom A f hf hmul
  obtain ⟨a, ha⟩ := (cohomologyπ_one_eq_zero_iff A z).mp (Subsingleton.elim _ _)
  exact ⟨a, fun g => (hz g).symm.trans (ha g)⟩

end Langlands.ProfiniteCohomology
