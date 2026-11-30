import Langlands.Correspondence.HenniartLadicClasses
import Mathlib.RepresentationTheory.Subrepresentation
import Langlands.Representation.Smooth.Definitions

/-!
# Stable subspaces of ℓ-adic representations

A subspace `W` of an ℓ-adic representation `A` of `H` that is stable under the image of a
homomorphism `ψ : G →* H` is a representation of `G`. This module shows that it inherits
continuity (for continuous `ψ`) and a finite model from `A`, and computes its fixed vectors.
-/

noncomputable section

universe uG uH uV

namespace Langlands.Henniart.LocalNumerical

open FiniteRepresentation

variable {G : Type uG} [Group G] {H : Type uH} [Group H]

/-- The representation of `G` on a subspace `W` of `A` stable under `ψ G`, as a
finite-dimensional representation with carrier `W`. -/
def stableSubspaceRepresentation (ℓ : ℕ) [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W) :
    FiniteRepresentation.{0, uG, uV} (PadicAlgCl ℓ) G :=
  FiniteRepresentation.of
    (Subrepresentation.toRepresentation
      (⟨W, fun g _ hw => hW g _ hw⟩ : Subrepresentation (A.representation.comp ψ)))

/-- The inclusion of the carrier of `stableSubspaceRepresentation` into `A`. -/
def stableSubspaceInclusion {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W) :
    (stableSubspaceRepresentation ℓ A ψ W hW) →ₗ[PadicAlgCl ℓ] A :=
  W.subtype

theorem stableSubspaceInclusion_injective {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W) :
    Function.Injective (stableSubspaceInclusion A ψ W hW) :=
  W.injective_subtype

theorem stableSubspaceInclusion_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (g : G) (w : stableSubspaceRepresentation ℓ A ψ W hW) :
    stableSubspaceInclusion A ψ W hW ((stableSubspaceRepresentation ℓ A ψ W hW).representation g w) =
      A.representation (ψ g) (stableSubspaceInclusion A ψ W hW w) := rfl

theorem range_stableSubspaceInclusion {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W) :
    LinearMap.range (stableSubspaceInclusion A ψ W hW) = W :=
  W.range_subtype

theorem stableSubspaceRepresentation_rank {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W) :
    (stableSubspaceRepresentation ℓ A ψ W hW).rank = Module.finrank (PadicAlgCl ℓ) W := rfl

/-- The fixed vectors of a subgroup `S` on `W` are the vectors of `W` fixed by `ψ S`. -/
theorem map_fixedVectors_stableSubspaceRepresentation {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (S : Subgroup G) :
    (fixedVectors (stableSubspaceRepresentation ℓ A ψ W hW).representation S).map
        (stableSubspaceInclusion A ψ W hW) =
      W ⊓ fixedVectors A.representation (S.map ψ) := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_inf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(w : W).2, ?_⟩
    change ∀ s : S.map ψ, A.representation s.val _ = _
    rintro ⟨_, ⟨s, hs, rfl⟩⟩
    exact congrArg (stableSubspaceInclusion A ψ W hW) (hw ⟨s, hs⟩)
  · rintro ⟨hvW, hv⟩
    refine ⟨(⟨v, hvW⟩ : W), ?_, rfl⟩
    change ∀ s : S, _ = _
    intro s
    apply stableSubspaceInclusion_injective A ψ W hW
    exact hv ⟨ψ s, Subgroup.mem_map_of_mem ψ s.2⟩

theorem finrank_fixedVectors_stableSubspaceRepresentation {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (S : Subgroup G) :
    Module.finrank (PadicAlgCl ℓ)
        (fixedVectors (stableSubspaceRepresentation ℓ A ψ W hW).representation S) =
      Module.finrank (PadicAlgCl ℓ) ↥(W ⊓ fixedVectors A.representation (S.map ψ)) := by
  rw [← map_fixedVectors_stableSubspaceRepresentation A ψ W hW S]
  exact (Submodule.equivMapOfInjective _ (stableSubspaceInclusion_injective A ψ W hW)
    _).finrank_eq

/-- The action on the stable subspace, written through a left inverse `π` of the inclusion. -/
private theorem stableSubspaceRepresentation_eq_comp {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (π : A →ₗ[PadicAlgCl ℓ] stableSubspaceRepresentation ℓ A ψ W hW)
    (hπ : π ∘ₗ stableSubspaceInclusion A ψ W hW = LinearMap.id) (g : G) :
    (stableSubspaceRepresentation ℓ A ψ W hW).representation g =
      π ∘ₗ A.representation (ψ g) ∘ₗ stableSubspaceInclusion A ψ W hW := by
  refine LinearMap.ext fun w => ?_
  have h := LinearMap.congr_fun hπ ((stableSubspaceRepresentation ℓ A ψ W hW).representation g w)
  rw [LinearMap.comp_apply, stableSubspaceInclusion_apply] at h
  exact h.symm

/-- A stable subspace of a representation defined over a finite extension of `ℚ_ℓ` is
again defined over a finite extension: its matrix entries in any basis are polynomial in
those of `A` and in finitely many coordinates. -/
theorem isLadicDefinedOverFiniteExtension_stableSubspaceRepresentation {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (stableSubspaceRepresentation ℓ A ψ W hW) := by
  obtain ⟨L, hL, b, hb⟩ := hA
  let ι := stableSubspaceInclusion A ψ W hW
  let c := Module.finBasis (PadicAlgCl ℓ) (stableSubspaceRepresentation ℓ A ψ W hW)
  obtain ⟨π, hπ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (stableSubspaceInclusion_injective A ψ W hW))
  let P := LinearMap.toMatrix b c π
  let Q := LinearMap.toMatrix c b ι
  let m := Module.finrank (PadicAlgCl ℓ) (stableSubspaceRepresentation ℓ A ψ W hW)
  let n := Module.finrank (PadicAlgCl ℓ) A
  let S : Set (PadicAlgCl ℓ) := Set.range (fun x : Fin m × Fin n => P x.1 x.2) ∪
    Set.range (fun x : Fin n × Fin m => Q x.1 x.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Finite S := hS.to_subtype
  let M := IntermediateField.adjoin ℚ_[ℓ] S
  have hM : FiniteDimensional ℚ_[ℓ] M :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let := hL
  let := hM
  refine ⟨L ⊔ M, inferInstance, c, ?_⟩
  intro g i j
  have hmat : c.repr ((stableSubspaceRepresentation ℓ A ψ W hW).representation g (c j)) i =
      (P * (LinearMap.toMatrix b b (A.representation (ψ g)) * Q)) i j := by
    rw [← LinearMap.toMatrix_apply c c, stableSubspaceRepresentation_eq_comp A ψ W hW π hπ g,
      LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_comp c b b]
  rw [hmat]
  simp only [Matrix.mul_apply]
  apply sum_mem
  intro k _
  apply mul_mem
  · exact (le_sup_right : M ≤ L ⊔ M)
      (IntermediateField.subset_adjoin ℚ_[ℓ] S (Or.inl ⟨(i, k), rfl⟩))
  · apply sum_mem
    intro l _
    apply mul_mem
    · rw [LinearMap.toMatrix_apply]
      exact (le_sup_left : L ≤ L ⊔ M) (hb (ψ g) k l)
    · exact (le_sup_right : M ≤ L ⊔ M)
        (IntermediateField.subset_adjoin ℚ_[ℓ] S (Or.inr ⟨(l, j), rfl⟩))

/-- A stable subspace of a continuous representation is continuous along a continuous `ψ`. -/
theorem isLadicContinuous_stableSubspaceRepresentation {ℓ : ℕ} [Fact ℓ.Prime]
    [TopologicalSpace G] [TopologicalSpace H]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (ψ : G →* H)
    (W : Submodule (PadicAlgCl ℓ) A) (hW : ∀ (g : G), ∀ w ∈ W, A.representation (ψ g) w ∈ W)
    (hψ : Continuous ψ) (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (stableSubspaceRepresentation ℓ A ψ W hW) := by
  let V := stableSubspaceRepresentation ℓ A ψ W hW
  let ι := stableSubspaceInclusion A ψ W hW
  obtain ⟨π, hπ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (stableSubspaceInclusion_injective A ψ W hW))
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) A) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A)
  let : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A) := ⟨rfl⟩
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V)
  let : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V) := ⟨rfl⟩
  have : ContinuousAdd (Module.End (PadicAlgCl ℓ) V) :=
    IsModuleTopology.toContinuousAdd (PadicAlgCl ℓ) _
  let Φ : Module.End (PadicAlgCl ℓ) A →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) V :=
    { toFun := fun T => π ∘ₗ T ∘ₗ ι
      map_add' := fun S T => by simp only [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun a T => by
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }
  have hΦ : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ
  have heq : (fun g : G => V.representation g) = Φ ∘ A.representation ∘ ψ := by
    funext g
    exact stableSubspaceRepresentation_eq_comp A ψ W hW π hπ g
  change Continuous (fun g : G => V.representation g)
  rw [heq]
  exact hΦ.comp (hA.comp hψ)


end Langlands.Henniart.LocalNumerical
