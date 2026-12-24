import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.CupProof
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.LocalUnits

/-! # Integral coboundaries at unramified places -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open CategoryTheory Limits Tate groupCohomology
open GaloisCohomology.Local ClassFieldTheory.Local ClassFieldTheory.Global
open NumberField IsDedekindDomain Global.CompletionPadic Global.AdelicFunctoriality
open scoped MonoidalCategory Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A retract that kills the fundamental class kills the entire twisted first cohomology. -/
private theorem tensor_vanishing {G : Type} [Group G] [Fintype G]
    {A U : Rep.{0} IntegerScalars.{0} G} (i : U ⟶ A) (r : A ⟶ U) (hir : i ≫ r = 𝟙 U)
    (a : H2 A) (ha : IsTateClass A a) (hU : IsZero (H2 U))
    (D : Rep.{0} IntegerScalars.{0} G) [Module.Free IntegerScalars.{0} D] :
    IsZero (H1 (U ⊗ D)) := by
  have h2 : IsZero (tateCohomology U 2) :=
    hU.of_iso ((TateCohomology.isoGroupCohomology 2).app U)
  have h1 : IsZero (tateCohomology (U ⊗ D) (2 + (-1))) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    suffices ∀ x : tateCohomology (U ⊗ D) (2 + (-1)), x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    let H := tateCohomologyFunctor (R := IntegerScalars.{0}) (G := G) (2 + (-1))
    have hx : H.map (r ⊗ₘ 𝟙 D) (H.map (i ⊗ₘ 𝟙 D) x) = x := by
      rw [← ConcreteCategory.comp_apply, ← H.map_comp, MonoidalCategory.tensorHom_comp_tensorHom,
        hir, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
        H.map_id]
      rfl
    obtain ⟨y, hy⟩ := (freeTensorCup G A D a ha (-1)).surjective (H.map (i ⊗ₘ 𝟙 D) x)
    rw [← hx, ← hy]
    have hz : ∀ z : tateCohomology U 2, z = 0 :=
      fun z => (ModuleCat.isZero_iff_subsingleton.mp h2).elim _ _
    unfold H tensorH2Cup
    rw [tensorCup_naturality, hz ((tateCohomologyFunctor 2).map r _), map_zero, LinearMap.zero_apply]
  exact h1.of_iso (((TateCohomology.isoGroupCohomology 1).app (U ⊗ D)).symm ≪≫
    tateDegreeIso _ (by decide))

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
  [w.asIdeal.LiesOver v.asIdeal]

/-- Unramified valuation units tensored with a lattice of arbitrary action have zero `H¹`. -/
theorem integral_coboundary (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (D : Rep.{0} IntegerScalars.{0} Gal(w.adicCompletion E/v.adicCompletion F))
    [Module.Free IntegerScalars.{0} D]
    (z : Gal(w.adicCompletion E/v.adicCompletion F) → ↥(localUnitsRepresentation v w ⊗ D))
    (hz : ∀ g h, z (g * h) = (localUnitsRepresentation v w ⊗ D).ρ g (z h) + z g) :
    ∃ x : ↥(localUnitsRepresentation v w ⊗ D), ∀ g,
      z g = (localUnitsRepresentation v w ⊗ D).ρ g x - x := by
  classical
  let : ValuativeRel (v.adicCompletion F) := (topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) := (topologicalData v).localField
  have := isGalois_adicCompletion v w
  have := FiniteExtension.local_finite v w
  let := Fintype.ofFinite Gal(w.adicCompletion E/v.adicCompletion F)
  let K := AlgebraicClosure (w.adicCompletion E)
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have : IsAlgClosure (v.adicCompletion F) K := ⟨inferInstance, Algebra.IsAlgebraic.trans _ (w.adicCompletion E) _⟩
  obtain ⟨a, ha, _⟩ := (finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K).2.2.1
  have hc := localTateClass finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K a ha
  obtain ⟨π, hπ1, hπ⟩ := exists_fixed_uniformizer v w he
  have ht := tensor_vanishing _ _ (localUnitsInclusion_comp_unitsRetraction v w hπ1 hπ)
    a hc (GaloisCohomology.isZero_H2_localUnits_of_ramificationIdx v w he) D
  let c : cocycles₁ (localUnitsRepresentation v w ⊗ D) := ⟨z, (mem_cocycles₁_iff _).mpr hz⟩
  obtain ⟨x, hx⟩ := (H1π_eq_zero_iff c).mp ((ModuleCat.isZero_iff_subsingleton.mp ht).elim _ _)
  exact ⟨x, fun g => (congrFun hx g).symm⟩

end Langlands.Stabilization.Elliptic.AdelicLocalization
