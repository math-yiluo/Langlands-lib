import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.CupProof
import Langlands.Cohomology.Tate.ZeroProof
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.LocalUnits

/-! # Norms of unramified units tensored with a lattice -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.UnramifiedTensorNorm

open CategoryTheory Limits Tate groupCohomology
open GaloisCohomology.Local ClassFieldTheory.Local ClassFieldTheory.Global
open NumberField IsDedekindDomain Global.CompletionPadic Global.AdelicFunctoriality
open scoped MonoidalCategory Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A retract that kills a Tate class kills degree-zero Tate cohomology after tensoring with a
free lattice. -/
theorem tensor_vanishing_zero {G : Type} [Group G] [Fintype G]
    {A U : Rep.{0} IntegerScalars.{0} G} (i : U ⟶ A) (r : A ⟶ U) (hir : i ≫ r = 𝟙 U)
    (a : H2 A) (ha : IsTateClass A a) (hU : IsZero (H2 U))
    (D : Rep.{0} IntegerScalars.{0} G) [Module.Free IntegerScalars.{0} D] :
    IsZero (tateCohomology (U ⊗ D) 0) := by
  have h2 : IsZero (tateCohomology U 2) :=
    hU.of_iso ((TateCohomology.isoGroupCohomology 2).app U)
  have h0 : IsZero (tateCohomology (U ⊗ D) (2 + (-2))) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    suffices ∀ x : tateCohomology (U ⊗ D) (2 + (-2)), x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    let H := tateCohomologyFunctor (R := IntegerScalars.{0}) (G := G) (2 + (-2))
    have hx : H.map (r ⊗ₘ 𝟙 D) (H.map (i ⊗ₘ 𝟙 D) x) = x := by
      rw [← ConcreteCategory.comp_apply, ← H.map_comp, MonoidalCategory.tensorHom_comp_tensorHom,
        hir, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
        H.map_id]
      rfl
    obtain ⟨y, hy⟩ := (freeTensorCup G A D a ha (-2)).surjective (H.map (i ⊗ₘ 𝟙 D) x)
    rw [← hx, ← hy]
    have hz : ∀ z : tateCohomology U 2, z = 0 :=
      fun z => (ModuleCat.isZero_iff_subsingleton.mp h2).elim _ _
    unfold H tensorH2Cup
    rw [tensorCup_naturality, hz ((tateCohomologyFunctor 2).map r _), map_zero, LinearMap.zero_apply]
  exact h0.of_iso (tateDegreeIso _ (by decide))

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
  [w.asIdeal.LiesOver v.asIdeal]

/-- At an unramified place, every invariant of the valuation units tensored with a free lattice
is a norm. -/
theorem integral_norm (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (D : Rep.{0} IntegerScalars.{0} Gal(w.adicCompletion E/v.adicCompletion F))
    [Module.Free IntegerScalars.{0} D]
    (y : (localUnitsRepresentation v w ⊗ D).ρ.invariants) :
    y ∈ normImage (localUnitsRepresentation v w ⊗ D) := by
  classical
  let : ValuativeRel (v.adicCompletion F) := (topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) := (topologicalData v).localField
  have := isGalois_adicCompletion v w
  have := FiniteExtension.local_finite v w
  let K := AlgebraicClosure (w.adicCompletion E)
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have : IsAlgClosure (v.adicCompletion F) K :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans _ (w.adicCompletion E) _⟩
  obtain ⟨a, ha, _⟩ := (finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K).2.2.1
  have hc := localTateClass finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K a ha
  obtain ⟨π, hπ1, hπ⟩ := exists_fixed_uniformizer v w he
  have ht := tensor_vanishing_zero _ _ (localUnitsInclusion_comp_unitsRetraction v w hπ1 hπ)
    a hc (GaloisCohomology.isZero_H2_localUnits_of_ramificationIdx v w he) D
  rw [← zeroClass_eq_zero_iff]
  exact (ModuleCat.isZero_iff_subsingleton.mp ht).elim
    (zeroClass (localUnitsRepresentation v w ⊗ D) y) 0

end Langlands.Stabilization.Elliptic.UnramifiedTensorNorm
