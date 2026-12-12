import Langlands.Representation.RealReductive.CompactCartanMultiplicityOneNoetherian
import Langlands.Representation.RealReductive.HarishChandraTranslationNoetherian
import Langlands.Representation.RealReductive.HarishChandraTranslationPrimary

/-! # Irreducibility of translation from a primary round trip -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The round trip of each irreducible quotient of `T` has that quotient as its common
constituent type. -/
def HasPrimaryRoundTrips (T F : GKModule.{u, v, w} R) [FiniteDimensional ℂ F.Space]
    (χ ψ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) : Prop :=
  ∀ (S : GKModule.{u, v, w} R) (q : T.Space →ₗ[ℂ] S.Space),
    S.IsIrreducible → T.IsIntertwiner S q → Function.Surjective q →
    (S.roundTripTranslation F χ ψ hR).HasPrimaryCompositionFactors S

/-- A nonzero Harish-Chandra module satisfying the ascending chain condition has an
irreducible quotient. -/
theorem exists_simple_quotient_of_wellFoundedGT (T : GKModule.{u, v, w} R)
    (hT : Nontrivial T.Space) (hacc : WellFoundedGT T.StableLattice) :
    ∃ (S : GKModule.{u, v, w} R) (q : T.Space →ₗ[ℂ] S.Space), S.IsIrreducible ∧
      T.IsIntertwiner S q ∧ Function.Surjective q := by
  let := hacc
  have hbot : (⊥ : T.StableLattice) < ⊤ := by
    change (⊥ : Submodule ℂ T.Space) < ⊤
    exact bot_lt_top
  obtain ⟨a, ha⟩ := exists_covBy_of_wellFoundedGT (not_isMin_of_lt hbot)
  let e : T.Space →ₗ[ℂ] (⊤ : T.StableLattice).val := Submodule.topEquiv.symm.toLinearMap
  let q : T.Space →ₗ[ℂ] (T.subquotient a ⊤).Space :=
    (a.val.comap (⊤ : T.StableLattice).val.subtype).mkQ.comp e
  have hsurj : Function.Surjective e := Submodule.topEquiv.symm.surjective
  exact ⟨T.subquotient a ⊤, q, isIrreducibleGKModule_stableQuotient_of_covBy ha,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, (Submodule.mkQ_surjective _).comp hsurj⟩

variable (X F : GKModule.{u, v, w} R) [FiniteDimensional ℂ F.Space]
  (hR : R.IsInnerType) (χ : R.envelopingCenter → ℂ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)

/-- Under the ascending chain condition, primary round trips of simple quotients imply that
the translation has a common constituent type. -/
theorem exists_hasPrimaryCompositionFactors_translation_of_wellFoundedGT
    (hfin : ∀ z, IsEnvelopingCenterFinite R (X.tensor F).lieAction z)
    (hX : X.IsIrreducible) (hψ : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
    (hne : Nontrivial (X.translation F χ hR).Space)
    (hacc : WellFoundedGT (X.translation F χ hR).StableLattice)
    (hround : (X.translation F χ hR).HasPrimaryRoundTrips F χ ψ hR) :
    ∃ S : GKModule.{u, v, w} R, S.IsIrreducible ∧
      (X.translation F χ hR).HasPrimaryCompositionFactors S := by
  obtain ⟨S, q, hS, hq, hsurj⟩ := (X.translation F χ hR).exists_simple_quotient_of_wellFoundedGT hne hacc
  have hq₀ : q ≠ 0 := by
    let : Nontrivial S.Space := hS.1
    obtain ⟨s, hs⟩ := exists_ne (0 : S.Space)
    obtain ⟨x, rfl⟩ := hsurj s
    exact fun h => hs (LinearMap.congr_fun h x)
  obtain ⟨i, hi, hiK, hiLie⟩ :=
    X.exists_injective_intertwiner_of_translation F S hR χ ψ hfin hX hψ q hq hq₀
  have hi' : X.IsIntertwiner (S.translation F.finiteDual ψ hR) i :=
    ⟨fun k x => Subtype.ext (hiK k x), fun Z x => Subtype.ext (hiLie Z x)⟩
  exact ⟨S, hS, (hround S q hS hq hsurj).of_injective
    (isIntertwiner_translationMap F χ hR hi') (translationMap_injective F χ hR hi' hi)⟩

/-- For an irreducible admissible source with scalar central action, primary round trips and
compact highest-weight multiplicity one imply irreducibility of its translation. -/
theorem isIrreducible_translation_of_compactHighestWeight_finrank_one
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ)
    (hX : X.IsIrreducible) (hadm : X.IsAdmissible)
    (hψ : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
    (hround : (X.translation F χ hR).HasPrimaryRoundTrips F χ ψ hR)
    (hone : Module.finrank ℂ (R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
      (X.translation F χ hR).lieAction ν) = 1) :
    (X.translation F χ hR).IsIrreducible := by
  have hfin := isEnvelopingCenterFinite_of_admissible R (X.tensor F).compatible
    (isAdmissibleGKModule_tensor hadm F.compatible.2.1)
    (fun k z hz => innerTypeEnvelopingCenter A G R hR (k : G) z hz)
  have hfg : X.IsFinitelyGenerated := moduleFinite_of_isIrreducibleGKModule X.compatible hX
  have hacc := (X.translation F χ hR).wellFoundedGT_of_isFinitelyGenerated
    (X.isFinitelyGenerated_translation F χ hR hfg)
  let := Module.finite_of_finrank_eq_succ hone
  have hpos : 0 < Module.finrank ℂ (R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ)
      (X.translation F χ hR).lieAction ν) := hone.symm ▸ Nat.zero_lt_one
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hne : Nontrivial (X.translation F χ hR).Space :=
    ⟨⟨x.val, 0, fun h => hx (Subtype.ext h)⟩⟩
  obtain ⟨S, _, hS⟩ := exists_hasPrimaryCompositionFactors_translation_of_wellFoundedGT
    X F hR χ ψ hfin hX hψ hne hacc hround
  exact isIrreducible_of_compactHighestWeight_finrank_one_of_wellFoundedGT Δ ν h𝔱 hacc hS hone

end Langlands.RealReductive.GKModule
