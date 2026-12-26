import Langlands.GroupScheme.GenericKernelTorsionTriviality

/-! # Torsion points over connected test schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

/-- Let `G` be a smooth separated commutative group scheme over `S` and `m` invertible on `S`.
A point of `G` over a connected test scheme that is killed by `m` and is trivial along one
section of the test scheme is trivial. -/
theorem eq_one_of_pow_eq_one_of_connected_test {S : Scheme.{u}}
    (G : Grp (Over S)) [IsCommMonObj G.X] [Smooth G.X.hom] [IsSeparated G.X.hom]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) {T : Over S} [ConnectedSpace T.left]
    (y : T ⟶ G.X) (hy : y ^ m = 1) (a : 𝟙_ (Over S) ⟶ T) (ha : a ≫ y = 1) : y = 1 := by
  let E := torsion G (m : ℤ)
  let incl := (torsionι G (m : ℤ)).hom.hom
  have : Etale E.X.hom := torsion_etale_of_smooth G m hm
  have hsE : η[E.X].left ≫ E.X.hom = 𝟙 S := (Over.w η[E.X]).trans rfl
  have : IsOpenImmersion η[E.X].left := isOpenImmersion_of_etale_section E.X.hom _ hsE
  have : IsSeparated E.X.hom := by
    rw [← Over.w incl]
    infer_instance
  have : IsClosedImmersion η[E.X].left := by
    have : IsClosedImmersion (η[E.X].left ≫ E.X.hom) := by
      rw [hsE]
      exact MorphismProperty.id_mem @IsClosedImmersion _
    exact IsClosedImmersion.of_comp η[E.X].left E.X.hom
  obtain ⟨σ, hσ⟩ := (exists_torsion_lift_iff_pow G m y).mpr hy
  have haσ : a ≫ σ = 1 := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, hσ, ha, MonObj.one_comp]
  let U : Set E.X.left := Set.range η[E.X].left
  have hU : IsClopen (σ.left ⁻¹' U) :=
    ⟨η[E.X].left.isClosedEmbedding.isClosed_range.preimage σ.left.continuous,
      η[E.X].left.isOpenEmbedding.isOpen_range.preimage σ.left.continuous⟩
  obtain ⟨t⟩ : Nonempty T.left := inferInstance
  have hmem : a.left (T.hom t) ∈ σ.left ⁻¹' U := by
    change σ.left (a.left (T.hom t)) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, haσ, Hom.one_def]
    exact ⟨_, rfl⟩
  have huniv := hU.eq_univ ⟨_, hmem⟩
  have hσ1 : σ = 1 := by
    apply eq_one_of_range_subset_unit
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ σ.left ⁻¹' U := by
      rw [huniv]
      trivial
    exact hp
  rw [← hσ, hσ1, MonObj.one_comp]

end Langlands.GroupScheme
