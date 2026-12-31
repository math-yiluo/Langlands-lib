import Langlands.Algebra.HighestSpaceSplitting
import Langlands.GroupScheme.MatrixRepresentation.OperatorModule
import Langlands.GroupScheme.Rational.SplitHighestWeightClassificationProof
import Langlands.GroupScheme.Rational.PathFundamentalWeights
import Langlands.GroupScheme.Reductive.HighestWeightSubquotient
import Langlands.GroupScheme.Reductive.SplitLeviIsotypicWeights

/-! # Highest spaces of a representation of a split pinned group -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open scoped Matrix

namespace Langlands.GroupScheme.SplitPinning

open MatrixRepresentation Langlands.Algebra.HighestSpaceSplitting

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G)
    {n : Type} [Fintype n] [DecidableEq n]

/-- The weight space of `ρ` at `μ`, as a `k`-subspace of the operator module of `ρ`. -/
def moduleWeightSpace (ρ : MatrixRepresentation G n) (μ : characterLattice p.torus) :
    Submodule k (OperatorModule ρ) :=
  (p.representationWeightSpace ρ μ).map (toModule ρ).toLinearMap

/-- The dominance order on weights: `μ` lies below `lam` when `lam - μ` is a sum of simple
roots. -/
def weightLE (μ lam : characterLattice p.torus) : Prop :=
  lam - μ ∈ p.positiveRootMonoid

theorem toModule_mem_moduleWeightSpace (ρ : MatrixRepresentation G n)
    (μ : characterLattice p.torus) (v : n → k) :
    toModule ρ v ∈ p.moduleWeightSpace ρ μ ↔ v ∈ p.representationWeightSpace ρ μ := by
  rw [moduleWeightSpace, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem iSupIndep_moduleWeightSpace (ρ : MatrixRepresentation G n) :
    iSupIndep (p.moduleWeightSpace ρ) :=
  (p.iSupIndep_representationWeightSpace ρ).map_orderIso
    (Submodule.orderIsoMapComap (toModule ρ))

theorem restrictScalars_inf_moduleWeightSpace (ρ : MatrixRepresentation G n)
    (S : Submodule (OperatorAlgebra G) (OperatorModule ρ)) (μ : characterLattice p.torus) :
    S.restrictScalars k ⊓ p.moduleWeightSpace ρ μ =
      (p.representationWeightSpace ρ μ ⊓ coordinateSubspace S).map
        (toModule ρ).toLinearMap := by
  ext x
  obtain ⟨v, rfl⟩ := (toModule ρ).surjective x
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, toModule_mem_moduleWeightSpace,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_inf,
    mem_coordinateSubspace]
  exact and_comm

theorem finrank_inf_moduleWeightSpace (ρ : MatrixRepresentation G n)
    (S : Submodule (OperatorAlgebra G) (OperatorModule ρ)) (μ : characterLattice p.torus) :
    finrank k (S.restrictScalars k ⊓ p.moduleWeightSpace ρ μ : Submodule k (OperatorModule ρ)) =
      finrank k (p.representationWeightSpace ρ μ ⊓ coordinateSubspace S :
        Submodule k (n → k)) := by
  rw [restrictScalars_inf_moduleWeightSpace, LinearEquiv.finrank_map_eq]

/-- A simple submodule of the operator module is the operator module of an irreducible
representation `τ` whose weight multiplicities are those of the submodule. -/
theorem exists_coordinates_of_isSimpleModule (ρ : MatrixRepresentation G n)
    (S : Submodule (OperatorAlgebra G) (OperatorModule ρ))
    [IsSimpleModule (OperatorAlgebra G) S] :
    ∃ (r : ℕ) (τ : MatrixRepresentation G (Fin r))
      (_ : OperatorModule τ ≃ₗ[OperatorAlgebra G] S),
      τ.IsIrreducible ∧ ∀ μ, finrank k (p.representationWeightSpace τ μ) =
        finrank k (S.restrictScalars k ⊓ p.moduleWeightSpace ρ μ :
          Submodule k (OperatorModule ρ)) := by
  let V := coordinateSubspace S
  have hV : ρ.IsStableSubspace V := isStableSubspace_coordinateSubspace S
  obtain ⟨r, B, P, hPB, hcols, hproj⟩ := exists_subspace_split_coordinates V
  have hstable := hV.isStableCoordinates B P hcols hproj
  let τ := restrictCoordinates ρ B P hPB hstable
  have hB : Intertwines τ ρ B := intertwines_restrictCoordinates ρ B P hPB hstable
  have hinj : Function.Injective hB.toModuleMap := by
    intro w w' hww'
    obtain ⟨v, rfl⟩ := (toModule τ).surjective w
    obtain ⟨v', rfl⟩ := (toModule τ).surjective w'
    rw [hB.toModuleMap_toModule, hB.toModuleMap_toModule] at hww'
    have h := congrArg (fun z : n → k => P *ᵥ z) ((toModule ρ).injective hww')
    simp only [Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec] at h
    rw [h]
  have hrange : LinearMap.range hB.toModuleMap = S := by
    ext w
    obtain ⟨v, rfl⟩ := (toModule ρ).surjective w
    constructor
    · rintro ⟨w', hw'⟩
      obtain ⟨u, rfl⟩ := (toModule τ).surjective w'
      rw [hB.toModuleMap_toModule] at hw'
      rw [← hw', ← mem_coordinateSubspace]
      have hu : B *ᵥ u = ∑ j, u j • (fun a => B a j) := by
        funext a
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hu]
      exact V.sum_mem fun j _ => V.smul_mem _ (hcols j)
    · intro hv
      refine ⟨toModule τ (P *ᵥ v), ?_⟩
      rw [hB.toModuleMap_toModule, Matrix.mulVec_mulVec]
      rw [hproj v ((mem_coordinateSubspace S v).mpr hv)]
  let ψ : OperatorModule τ ≃ₗ[OperatorAlgebra G] S :=
    (LinearEquiv.ofInjective hB.toModuleMap hinj).trans (LinearEquiv.ofEq _ _ hrange)
  have : IsSimpleModule (OperatorAlgebra G) (OperatorModule τ) := IsSimpleModule.congr ψ
  refine ⟨r, τ, ψ, isIrreducible_of_isSimpleModule, fun μ => ?_⟩
  rw [p.finrank_representationWeightSpace_restrictCoordinates ρ V B P hPB hcols hproj hstable μ,
    finrank_inf_moduleWeightSpace]

/-- A submodule all of whose weights lie below `lam` lies in the sum of the weight spaces
below `lam`. -/
theorem restrictScalars_le_lowerSpace (ρ : MatrixRepresentation G n)
    (S : Submodule (OperatorAlgebra G) (OperatorModule ρ)) (lam : characterLattice p.torus)
    (h : ∀ μ, finrank k (S.restrictScalars k ⊓ p.moduleWeightSpace ρ μ :
      Submodule k (OperatorModule ρ)) ≠ 0 → p.weightLE μ lam) :
    S.restrictScalars k ≤ lowerSpace (p.moduleWeightSpace ρ) p.weightLE lam := by
  intro x hx
  obtain ⟨v, rfl⟩ := (toModule ρ).surjective x
  have hv : v ∈ coordinateSubspace S := hx
  have hmem := IsStableSubspace.le_iSup_inf_weightSpace p
    (isStableSubspace_coordinateSubspace S) hv
  have hle : ⨆ μ, (coordinateSubspace S ⊓ p.representationWeightSpace ρ μ) ≤
      (lowerSpace (p.moduleWeightSpace ρ) p.weightLE lam).comap (toModule ρ).toLinearMap := by
    refine iSup_le fun μ => ?_
    by_cases hμ : finrank k (S.restrictScalars k ⊓ p.moduleWeightSpace ρ μ :
        Submodule k (OperatorModule ρ)) = 0
    · rw [finrank_inf_moduleWeightSpace, Submodule.finrank_eq_zero] at hμ
      rw [inf_comm, hμ]
      exact bot_le
    · intro w hw
      exact le_iSup₂ (f := fun ν (_ : p.weightLE ν lam) => p.moduleWeightSpace ρ ν) μ (h μ hμ)
        ((p.toModule_mem_moduleWeightSpace ρ μ w).mpr hw.2)
  exact hle hmem

/-- A simple submodule whose `lam`-weight space is a line and whose weights lie below `lam`
is the operator module of a representation of highest weight `lam`. -/
theorem exists_isHighestWeight_of_isSimpleModule_of_le_lowerSpace (ρ : MatrixRepresentation G n)
    (S : Submodule (OperatorAlgebra G) (OperatorModule ρ))
    [IsSimpleModule (OperatorAlgebra G) S] (lam : characterLattice p.torus)
    (h1 : finrank k (S.restrictScalars k ⊓ p.moduleWeightSpace ρ lam :
      Submodule k (OperatorModule ρ)) = 1)
    (hle : S.restrictScalars k ≤ lowerSpace (p.moduleWeightSpace ρ) p.weightLE lam) :
    ∃ (r : ℕ) (τ : MatrixRepresentation G (Fin r))
      (_ : OperatorModule τ ≃ₗ[OperatorAlgebra G] S), p.IsHighestWeight τ lam := by
  obtain ⟨r, τ, ψ, hτ, hfin⟩ := p.exists_coordinates_of_isSimpleModule ρ S
  obtain ⟨lam₁, -, hlam₁, -⟩ := p.exists_isHighestWeight_isRealizedBy_intertwines τ hτ
  have e1 : lam₁ - lam ∈ p.positiveRootMonoid := by
    refine hlam₁.2.2.2 lam fun h0 => ?_
    have := (hfin lam).trans h1
    rw [h0, finrank_bot] at this
    exact zero_ne_one this
  have e2 : lam - lam₁ ∈ p.positiveRootMonoid := by
    have hf := (hfin lam₁).symm.trans hlam₁.2.2.1
    obtain ⟨x, hx0, -⟩ := finrank_eq_one_iff'.mp hf
    exact rel_of_mem_lowerSpace (p.iSupIndep_moduleWeightSpace ρ)
      (fun h => hx0 (Subtype.ext h)) x.2.2 (hle x.2.1)
  have heq : lam₁ = lam := p.eq_of_sub_mem_positiveRootMonoid e1 e2
  exact ⟨r, τ, ψ, heq ▸ hlam₁⟩

/-- The operator module of a semisimple representation of a split pinned group, with its
weight spaces and the dominance order, satisfies the hypotheses on highest spaces. -/
theorem isHighestWeightModule (ρ : MatrixRepresentation G n) (hρ : ρ.IsSemisimple) :
    IsHighestWeightModule (OperatorAlgebra G) (p.moduleWeightSpace ρ) p.weightLE where
  semisimple := isSemisimpleModule_of_sSup_eq_top hρ
  indep := p.iSupIndep_moduleWeightSpace ρ
  antisymm a b hab hba := p.eq_of_sub_mem_positiveRootMonoid hba hab
  mapsTo f μ x hx := by
    obtain ⟨v, rfl⟩ := (toModule ρ).surjective x
    rw [toModule_mem_moduleWeightSpace] at hx
    rw [← toModule_coordinateMap, toModule_mem_moduleWeightSpace]
    have := mulVec_mem_representationWeightSpace (p := p) (intertwines_toMatrix' f) hx
    rwa [LinearMap.toMatrix'_mulVec] at this
  exists_highest S hS := by
    obtain ⟨r, τ, ψ, hτ, hfin⟩ := p.exists_coordinates_of_isSimpleModule ρ S
    obtain ⟨lam, -, hlam, -⟩ := p.exists_isHighestWeight_isRealizedBy_intertwines τ hτ
    refine ⟨lam, (hfin lam).symm.trans hlam.2.2.1, ?_⟩
    refine p.restrictScalars_le_lowerSpace ρ S lam fun μ hμ => hlam.2.2.2 μ fun h0 => hμ ?_
    rw [← hfin μ, h0, finrank_bot]
  nonempty_linearEquiv S S' lam hS hS' h1 hle h1' hle' := by
    obtain ⟨r, τ, ψ, hτ⟩ := p.exists_isHighestWeight_of_isSimpleModule_of_le_lowerSpace ρ S lam h1 hle
    obtain ⟨r', τ', ψ', hτ'⟩ := p.exists_isHighestWeight_of_isSimpleModule_of_le_lowerSpace ρ S' lam h1' hle'
    obtain ⟨C, hC, hCb⟩ :=
      ((splitHighestWeightClassification k G p).2.1 r r' τ τ' lam lam hτ hτ').mpr rfl
    exact ⟨ψ.symm.trans ((hC.toLinearEquiv hCb).trans ψ')⟩

end Langlands.GroupScheme.SplitPinning
