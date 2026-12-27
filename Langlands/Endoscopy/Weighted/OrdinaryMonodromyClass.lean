import Langlands.Endoscopy.Weighted.ToralDegreeComponents
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Mathlib.Algebra.Group.AddChar

/-! # Transport of a local rational class to monodromy coinvariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.TorusPointsTensorGalois LocalDuality GeometricLie Multiplicative Representation
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {D : BasedDatum} {G : Type*} [Group G] (m : G →* D.datum.Aut)

namespace ToralMonodromy

/-- The additive character convention for a complex character of a submodule. -/
def asAddChar {Y : Type*} [AddCommGroup Y] (χ : Multiplicative Y →* ℂˣ) : AddChar Y ℂ :=
  AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp χ)

end ToralMonodromy

open ToralMonodromy
namespace LocalLieFamily.OrdinaryChart
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
  (A : U.OrdinaryChart b X)

local notation "K" => SeparableClosure F

/-- The chart action on weights takes values in the chosen monodromy image. -/
def ActsThrough (A : U.OrdinaryChart b X) (m : G →* D.datum.Aut) : Prop :=
  ∀ τ : Gal(K/F), ∃ g : G, latticeAction A.characters τ = (m g).weightEquiv.toLinearMap

variable (h : A.ActsThrough m)

include h in
private theorem project_action (τ : Gal(K/F)) (z : cocharacterLattice (baseChanged F K A.T)) :
    project m (A.cocharacters.symm (torusAction F K A.T τ z)) = project m (A.cocharacters.symm z) := by
  obtain ⟨g, hg⟩ := h τ⁻¹
  have he : A.cocharacters.symm (torusAction F K A.T τ z) =
      (m g).coweightEquiv (A.cocharacters.symm z) := by
    apply D.datum.flip.toPerfPair.injective
    refine LinearMap.ext fun x => ?_
    change D.datum.toLinearMap x (A.cocharacters.symm (torusAction F K A.T τ z)) =
      D.datum.toLinearMap x ((m g).coweightEquiv (A.cocharacters.symm z))
    rw [← (m g).toLinearMap_weightEquiv x, ← A.pairing, ← A.pairing,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have he' : A.characters ((m g).weightEquiv x) =
        characterLattice.galoisRepresentation F K A.T τ⁻¹ (A.characters x) := by
      change A.characters ((m g).weightEquiv.toLinearMap x) = _
      rw [← hg]
      simp [latticeAction]
    rw [he']
    exact latticePairing_galoisRepresentation_right F K A.T τ _ _
  rw [he]
  have hp := Coinvariants.mk_self_apply (LocalDuality.cocharacterAction m) g
    ((m g).coweightEquiv (A.cocharacters.symm z))
  change project m ((m g).coweightEquiv.symm ((m g).coweightEquiv (A.cocharacters.symm z))) = _ at hp
  rw [LinearEquiv.symm_apply_apply] at hp
  exact hp.symm

/-- Push from local cocharacter coinvariants to those for the chosen action. -/
def classPush : Coinvariants (torusAction F K A.T) →ₗ[ℤ] Classes m :=
  Coinvariants.lift _ ((project m).comp A.cocharacters.symm.toLinearMap)
    (fun τ => LinearMap.ext (project_action m A h τ))

theorem classPush_mk (y : D.Y) :
    classPush m A h (Coinvariants.mk (torusAction F K A.T) (A.cocharacters y)) = project m y := by
  change project m (A.cocharacters.symm (A.cocharacters y)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem index_torsion (c : (U.family.data b).C) :
    A.index c ∈ Submodule.torsion ℤ (Coinvariants (torusAction F K A.T)) :=
  (A.d (classInvariant K C.M (U.y b) A.j A.hj (U.orbit b).A c)).toAdd.property

variable {P : Submodule ℤ (Classes m)} (hP : P = Submodule.torsion ℤ (Classes m))

/-- The transported rational class in any presentation of the torsion subgroup. -/
def fineClass (c : (U.family.data b).C) : P :=
  ⟨classPush m A h (A.index c), by
    rw [hP]
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp (A.index_torsion c)
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    change (a : ℤ) • A.index c = 0 at ha
    change (a : ℤ) • classPush m A h (A.index c) = 0
    rw [← map_smul, ha, map_zero]⟩

theorem fineClass_of_lift (c : (U.family.data b).C) (y : D.Y)
    (hy : Coinvariants.mk (torusAction F K A.T) (A.cocharacters y) = A.index c) :
    (fineClass m A h hP c).val = project m y := by
  change classPush m A h (A.index c) = _
  rw [← hy, classPush_mk]

/-- If a chart evaluates a weight and the character has the same evaluations on
cocharacters of degree zero, the character reads the weight on each transported class. -/
theorem eval_fineClass {w : (U.family.data b).C → ℂ} {f : D.Y → ℂ} (hw : A.Evaluates w f)
    (χ : AddChar P ℂ) (hχ : ∀ y (hy : project m y ∈ P), χ ⟨project m y, hy⟩ = f y)
    (c : (U.family.data b).C) : w c = χ (fineClass m A h hP c) := by
  obtain ⟨κ, rfl, hκ⟩ := hw
  obtain ⟨z, hz⟩ := Coinvariants.mk_surjective (torusAction F K A.T) (A.index c)
  obtain ⟨y, rfl⟩ := A.cocharacters.surjective z
  have he := fineClass_of_lift m A h hP c y hz
  have hy : project m y ∈ P := he ▸ (fineClass m A h hP c).property
  have hc : fineClass m A h hP c = ⟨project m y, hy⟩ := Subtype.ext he
  rw [hc, hχ, ← hκ]
  exact classWeight_of_lift κ⁻¹ c (A.cocharacters y) hz

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
