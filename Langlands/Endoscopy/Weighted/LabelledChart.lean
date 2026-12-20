import Langlands.Endoscopy.Weighted.OrdinaryIndex
import Langlands.Endoscopy.Weighted.LabelLatticeAction
import Langlands.Endoscopy.Weighted.MatchingParameters
import Langlands.Endoscopy.Weighted.RegularLabellingProof
import Langlands.GroupScheme.Absolute.CocharacterAveraging

/-! # Ordinary classes for a prescribed lift of the common tame label -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation
open scoped CategoryTheory.MonObj

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

theorem RegularParameter.Matches.common_lift
    {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    (h : b.Matches P Q c) :
    ∃ (m : ToralLabel D (AlgebraicClosure k))
      (X : ToralPoint D P.tame.tameField) (Y : ToralPoint D Q.tame.tameField),
      toralOrbit S (P.tame.geometricPoint X) = b.val ∧
      toralOrbit S (Q.tame.geometricPoint Y) = c.val ∧
      HasToralLabel P.grading.graded X m ∧ HasToralLabel Q.grading.graded Y m := by
  obtain ⟨z, hb, hc⟩ := h
  obtain ⟨m, hm⟩ := labelOrbit_surjective S z.val
  obtain ⟨X, hx, hX⟩ := hb.representative hm
  obtain ⟨Y, hy, hY⟩ := hc.representative hm
  exact ⟨m, X, Y, hx, hy, hX, hY⟩

/-- A chart on a centralizer torus relative to a specified list in the label
orbit, including the integral cocharacter coordinates dual to its characters. -/
structure LabelledChart (P : LabelField π₀ π) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (l : ToralLabel D (AlgebraicClosure k)) (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  point : ToralPoint D P.tame.tameField
  label : HasToralLabel P.grading.graded point l
  characters : D.X ≃ₗ[ℤ] geometricCharacters T
  chart : ToralChart S ρ π.proj (P.tame.geometricPoint point) characters
  cocharacters : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F (SeparableClosure F) T)
  pairing (x : D.X) (y : D.Y) :
    latticePairing _ (characters x) (cocharacters y) = D.datum.toLinearMap x y

namespace LabelledChart

variable (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l U)

/-- Reconstruction at this chart. -/
abbrev Reconstructs : Prop :=
  LabelLatticeActionStatement S ρ P.grading π.proj π₀ A.point l A.characters

/-- The possible twists in the coordinates determined by this label. -/
def actionRange (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut)
    (S : Set D.I) (l : ToralLabel D (AlgebraicClosure k)) : Set (D.X →ₗ[ℤ] D.X) :=
  {a | ∃ (τ : TameOperator k) (w : leviWeyl D S),
    let u := w.val * (ρ (π₀ τ.gamma)).weightEquiv
    changeLabel u τ.onGrade l = l ∧ u.toLinearMap = a}

theorem character_range (ha : A.Reconstructs)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) :
    Set.range (latticeAction A.characters) = actionRange π₀ ρ S l := by
  have hac := ha tameOperatorStatement tameEquivariance toralAlgorithm hp
    P.matches_quotient A.label A.chart
  obtain ⟨hn, ht, hs⟩ := tameOperatorStatement P.tame
  let r : Gal(SeparableClosure F/F) →* Gal(P.tame.tameField/F) :=
    AlgEquiv.restrictNormalHom P.tame.tameField
  have hr (g : Gal(SeparableClosure F/F)) (x : P.tame.tameField) :
      g x.val = (r g x).val := (AlgEquiv.restrictNormalHom_apply P.tame.tameField g x).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨τ, hτ, _⟩ := hs (r g)
    obtain ⟨w, hw, _⟩ := hac.1 τ
    exact ⟨τ, w, hw, ((hac.2.1 τ g _ hτ (hr g) w).mp hw).symm⟩
  · rintro a ⟨τ, w, hw, he⟩
    obtain ⟨σ, hσ, _⟩ := ht τ
    have hr' : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
    obtain ⟨g, rfl⟩ := hr' σ
    exact ⟨g, ((hac.2.1 τ g _ hσ (hr g) w).mp hw).trans he⟩

theorem mass (ha : A.Reconstructs)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) :
    reductionMass A.characters = labelMass S l :=
  (ha tameOperatorStatement tameEquivariance toralAlgorithm hp
    P.matches_quotient A.label A.chart).2.2.2.2.1

/-- The actual cocharacter projection to geometric coinvariants. -/
def projection : D.Y →ₗ[ℤ] Coinvariants (torusAction F (SeparableClosure F) T) :=
  (Coinvariants.mk (torusAction F (SeparableClosure F) T)).comp A.cocharacters.toLinearMap

theorem pairing_action (g : Gal(SeparableClosure F/F)) (x : D.X) (y : D.Y) :
    D.datum.toLinearMap x (cocharacterAction (torusAction F (SeparableClosure F) T)
      A.cocharacters g y) = D.datum.toLinearMap (latticeAction A.characters g⁻¹ x) y := by
  rw [← A.pairing, ← A.pairing]
  simp only [cocharacterAction, latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact latticePairing_galoisRepresentation_right F (SeparableClosure F) T g _ _

private theorem cocharacter_subset
    (h : Set.range (latticeAction A.characters) ⊆ Set.range (latticeAction B.characters)) :
    Set.range (cocharacterAction (torusAction F (SeparableClosure F) T) A.cocharacters) ⊆
      Set.range (cocharacterAction (torusAction L (SeparableClosure L) U) B.cocharacters) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ := h (Set.mem_range_self g⁻¹)
  refine ⟨g'⁻¹, LinearMap.ext fun y => ?_⟩
  apply D.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun x => ?_
  change D.datum.toLinearMap x (cocharacterAction _ B.cocharacters g'⁻¹ y) =
    D.datum.toLinearMap x (cocharacterAction _ A.cocharacters g y)
  rw [B.pairing_action, A.pairing_action, inv_inv, hg']

theorem projection_eq_iff (ha : A.Reconstructs) (hb : B.Reconstructs)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) (x y : D.Y) :
    A.projection x = A.projection y ↔ B.projection x = B.projection y := by
  have hc := (A.character_range ha hp).trans (B.character_range hb hp).symm
  exact coinvariants_eq_iff_of_range _ _ A.cocharacters B.cocharacters
    (Set.Subset.antisymm (A.cocharacter_subset B hc.le) (B.cocharacter_subset A hc.ge)) x y

end LabelledChart
end Langlands.Endoscopy.Weighted
