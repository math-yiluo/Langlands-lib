import Langlands.Representation.RealReductive.InductionContinuousVectors

/-! # Continuous sections and change of compact picture -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe u w w' d

namespace Induction

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- Continuous sections in the model with right covariance and left translation. -/
def sections : Submodule ℂ (G → σ.Space) where
  carrier := {F | Continuous F ∧ ∀ (x : G) (s : P.inducingSubgroup),
    F (x * s) = P.inducingRep σ ν s⁻¹ (F x)}
  zero_mem' := ⟨continuous_const, fun _ _ => (map_zero _).symm⟩
  add_mem' {F D} hF hD := ⟨hF.1.add hD.1, fun x s => by
    simp only [Pi.add_apply, hF.2, hD.2, map_add]⟩
  smul_mem' z F hF := ⟨continuous_const.smul hF.1, fun x s => by
    simp only [Pi.smul_apply, hF.2, map_smul]⟩

variable {P σ ν}

/-- Continuous restriction to the maximal compact. -/
def onCompact (F : sections P σ ν) : C(R.maximalCompact, σ.Space) :=
  ⟨fun k => F.val k, F.property.1.comp continuous_subtype_val⟩

theorem onCompact_covariant (F : sections P σ ν) :
    P.IsCompactCovariant σ (onCompact F) := by
  intro k m hk hm
  have hs := P.leviSubgroup_le_inducingSubgroup hm.1
  have he := F.property.2 k ⟨m, hs⟩
  rw [P.inducingRep_of_mem σ ν (m := (⟨m, hs⟩ : P.inducingSubgroup)⁻¹)
    (P.zeroLeviSubgroup.inv_mem hm)] at he
  exact he

variable (P σ ν) in
/-- Pass to the Hilbert vector by taking the `L²` class on the maximal compact. -/
def embed : sections P σ ν →ₗ[ℂ] P.normalizedInductionSpace σ ν where
  toFun F := P.compactPictureVector ν (onCompact_covariant F)
  map_add' F D := Subtype.ext
    (map_add (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ) (onCompact F) (onCompact D))
  map_smul' z F := Subtype.ext
    (map_smul (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ) z (onCompact F))

/-- The ordinary action in this model. -/
def translate (g : G) (F : sections P σ ν) : sections P σ ν :=
  ⟨fun x => F.val (g⁻¹ * x), F.property.1.comp (continuous_const.mul continuous_id),
    fun x s => by simpa only [mul_assoc] using F.property.2 (g⁻¹ * x) s⟩

end Induction

open Langlands.Endoscopy.Archimedean.Induction in
/-- A change of group coordinates that matches pointwise norms of two
unitary inducing families changes all their section norms by the same factor. -/
def InductionSectionsStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    Function.Injective (embed P σ ν) ∧ DenseRange (embed P σ ν) ∧
    (∀ g F, embed P σ ν (translate g F) = P.normalizedInductionRep σ ν g (embed P σ ν F)) ∧
    (σ.IsUnitary → (∀ Y, (ν Y).re = 0) →
      ∀ (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup)
        (η : Q.ComplexDual), τ.IsUnitary → (∀ Y, (η Y).re = 0) →
        ∀ θ : G ≃* G, Continuous θ → Continuous θ.symm →
        ∃ c : ℝ, 0 < c ∧ ∀ (F : sections P σ ν) (D : sections Q τ η),
          (∀ x, ‖D.val (θ x)‖ = ‖F.val x‖) → ‖embed Q τ η D‖ = c * ‖embed P σ ν F‖)

end Langlands.Endoscopy.Archimedean
