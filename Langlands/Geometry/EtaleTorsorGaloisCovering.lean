import Langlands.Shimura.Coefficients.TorsorSectionSplittingProof
import Langlands.Cohomology.GaloisCoveringTrace
import Langlands.Shimura.Coefficients.EtaleCoverComparisonProof

/-! # Finite geometric étale torsors are Galois coverings of the small étale site -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Cohomology Langlands.Shimura.Coefficients

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ]

/-- The structure map of a finite geometric torsor covers the final object of the small étale
site. -/
theorem torsor_covering (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P) :
    Sieve.ofArrows (fun _ : Unit => P.V) (fun _ => terminal.from P.V) ∈
      Scheme.smallEtaleTopology X (⊤_ X.Etale) := by
  have h := etale_coversTop_of_surjective P.V hP.2.2.1
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ terminalIsTerminal] at h
  refine GrothendieckTopology.superset_covering _ ?_ h
  rintro W f ⟨i, ⟨g⟩⟩
  rw [Sieve.mem_ofArrows_iff]
  exact ⟨(), g, terminalIsTerminal.hom_ext _ _⟩

/-- On an étale scheme without points the empty sieve covers. -/
theorem bot_mem_of_isEmpty (U : X.Etale) (hU : IsEmpty U.left) :
    (⊥ : Sieve U) ∈ Scheme.smallEtaleTopology X U := by
  have h := (Scheme.ofArrows_mem_smallEtaleTopology_iff
    (Z := fun i : PEmpty.{u + 1} => i.elim) (W := U) (fun i => i.elim)).2
    (Set.eq_univ_of_forall fun x => hU.elim x)
  refine GrothendieckTopology.superset_covering _ ?_ h
  intro W f hf
  rw [Sieve.mem_ofArrows_iff] at hf
  obtain ⟨i, _, _⟩ := hf
  exact i.elim

/-- A finite geometric étale torsor `P` over `X`, with group `Γ`, is a Galois covering of the
final object of the small étale site of `X`, with deck transformations the action of `Γ`. -/
def galoisCovering (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P) :
    GaloisCovering (Scheme.smallEtaleTopology X) Γ P.V (⊤_ X.Etale) where
  p := terminal.from P.V
  covering := torsor_covering P hP
  deck γ := (P.ρ γ).asHom
  deck_one := by rw [map_one]; rfl
  deck_mul γ δ := by rw [map_mul]; rfl
  deck_comp _ := terminalIsTerminal.hom_ext _ _
  locally_transitive {U} f g _ := by
    have h := Scheme.smallEtaleTopology X |>.pullback_stable (prod.lift g (𝟙 U))
      (torsor_graphs_cover P hP (Over.mk f))
    refine GrothendieckTopology.superset_covering _ ?_ h
    intro W k hk
    rw [Sieve.pullback_apply, Sieve.mem_ofArrows_iff] at hk
    obtain ⟨γ, a, ha⟩ := hk
    have h₂ := congrArg (fun m => m ≫ (prod.snd : P.V ⨯ U ⟶ U)) ha
    have h₁ := congrArg (fun m => m ≫ (prod.fst : P.V ⨯ U ⟶ P.V)) ha
    simp only [Category.assoc, prod.lift_snd, prod.lift_fst, Category.comp_id] at h₁ h₂
    refine ⟨γ, ?_⟩
    rw [h₁, h₂]
    exact congrArg (fun m => a ≫ m) (prod.lift_fst _ _)
  locally_free {U} f γ hf := by
    by_cases hU : IsEmpty U.left
    · exact Or.inr (bot_mem_of_isEmpty U hU)
    · left
      obtain ⟨x⟩ := not_isEmpty_iff.mp hU
      let Ω := SeparableClosure (U.left.residueField x)
      let a : Spec (.of Ω) ⟶ U.left :=
        (Scheme.SpecToEquivOfField Ω U.left).symm
          ⟨x, CommRingCat.ofHom (algebraMap (U.left.residueField x) Ω)⟩
      have hγ : (a ≫ f.left) ≫ (P.ρ γ).asHom.left = a ≫ f.left := by
        rw [Category.assoc]
        exact congrArg (fun m => a ≫ m.left) hf
      have h1 : (a ≫ f.left) ≫ (P.ρ 1).asHom.left = a ≫ f.left := by
        rw [map_one]
        exact Category.comp_id _
      exact (hP.2.2.2 Ω (a ≫ f.left) (a ≫ f.left) rfl).unique hγ h1

end Langlands.Geometry.EtaleTorsorTrace
