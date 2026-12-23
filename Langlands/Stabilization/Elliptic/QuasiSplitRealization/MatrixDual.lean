import Langlands.Stabilization.Elliptic.QuasiSplitRealization.FiniteSection
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.OuterAction
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedDual

/-! # A representation of a pinned dual with prescribed matrix image -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

section Transport

variable {G G' : GroupScheme (Spec (CommRingCat.of ℂ))} {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (E : G ≅ G')

/-- Changing the source by an isomorphism preserves the matrix image. -/
theorem range_restrict_inv : (ρ.restrict E.inv).rationalMatrix.range = ρ.rationalMatrix.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x ≫ E.inv.hom.hom, (ρ.rationalMatrix_restrict E.inv x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨x ≫ E.hom.hom.hom, ?_⟩
    rw [MatrixRepresentation.rationalMatrix_restrict, Category.assoc,
      ← Grp.comp_hom_hom, E.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- Intertwining the scheme actions preserves the implementing matrix. -/
theorem implements_restrict_inv {σ : CategoryTheory.Aut G} {τ : CategoryTheory.Aut G'}
    (h : σ.asIso.hom ≫ E.hom = E.hom ≫ τ.asIso.hom)
    {x : ComplexGL n} (hx : Implements ρ x σ) : Implements (ρ.restrict E.inv) x τ := by
  have he : τ.asIso.hom ≫ E.inv = E.inv ≫ σ.asIso.hom := by
    apply (cancel_epi E.hom).mp
    rw [← Category.assoc, ← h, Category.assoc, E.hom_inv_id, Category.comp_id,
      ← Category.assoc, E.hom_inv_id, Category.id_comp]
  intro y
  rw [MatrixRepresentation.rationalMatrix_restrict, MatrixRepresentation.rationalMatrix_restrict,
    Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc]
  exact hx _

end Transport

variable {F : Type} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A closed representation identifying the complex dual with the matrix kernel,
with each pinned action implemented by a lift in the given extension. -/
structure PinnedRepresentation (L : MatrixLGroup Γ)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H) (a : Choice F H) where
  rep : MatrixRepresentation (complexDual (baseDatum hH a)) (Fin L.n)
  closed : IsClosedSubgroup rep
  range_eq : rep.rationalMatrix.range = L.dual
  action : ∀ σ : Γ, ∃ g : ComplexGL L.n, (g, σ) ∈ L.group ∧
    Implements rep g (dualPinnedAction (baseDatum hH a) (star hH a σ))

variable (L : MatrixLGroup Gal(AlgebraicClosure F/F))
variable {G : GroupScheme (Spec (CommRingCat.of ℂ))}
variable (ρ : MatrixRepresentation G (Fin L.n))

/-- Realization from a finite based action and implementing matrices for each
individual element of the absolute Galois group. -/
theorem exists_pinnedRepresentation_of_action [IsAffineHom G.X.hom]
    (p : SplitPinning G) (hρ : IsClosedSubgroup ρ) (hr : ρ.rationalMatrix.range = L.dual)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (δ : Gal(K/F) →* p.basedRootDatumAut)
    (hδ : ∀ τ : Γ, ∃ x : ComplexGL L.n, (x, τ) ∈ L.group ∧
      Implements ρ x (p.basedRootDatumAutLift (δ (τ.restrictNormal K)))) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (hH : IsQuasiSplit H) (a : Choice F H),
      Nonempty (PinnedRepresentation L hH.isConnectedReductive a) := by
  obtain ⟨H, hA, hL, hH, a, E, hE⟩ := exists_pinnedDual p K δ
  refine ⟨H, hA, hL, hH, a, ⟨⟨ρ.restrict E.inv, hρ.iso_comp E.symm,
    (range_restrict_inv ρ E).trans hr, fun τ => ?_⟩⟩⟩
  obtain ⟨x, hx, h⟩ := hδ τ
  exact ⟨x, hx, implements_restrict_inv ρ E (hE τ) h⟩

/-- A continuous homomorphic matrix section supplies the finite action, given
algebraic lifts of individual normalizing conjugations. -/
theorem exists_pinnedRepresentation_of_section (hG : IsConnectedReductive G)
    (hρ : IsClosedSubgroup ρ) (hr : ρ.rationalMatrix.range = L.dual)
    (hlift : ∀ x : ComplexGL L.n, x ∈ Subgroup.normalizer ρ.rationalMatrix.range →
      ∃ e : G ≅ G, ∀ y : rationalPoints G,
        ρ.rationalMatrix (y ≫ e.hom.hom.hom) = x * ρ.rationalMatrix y * x⁻¹)
    (s : Γ →* ComplexGL L.n) (hc : Continuous s) (hs : ∀ τ : Γ, (s τ, τ) ∈ L.group) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (hH : IsQuasiSplit H) (a : Choice F H),
      Nonempty (PinnedRepresentation L hH.isConnectedReductive a) := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  obtain ⟨p⟩ := splitPinningExistence ℂ G hG T hT i hi
  obtain ⟨π, -, hp⟩ := exists_normalizerAction ρ p hρ hlift
  obtain ⟨K, t, ht⟩ := exists_finiteSection L s hc hs
  have hn : Subgroup.normalizer (L.dual : Set (ComplexGL L.n)) ≤
      Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL L.n)) := by rw [hr]
  let u := (Subgroup.inclusion hn).comp t
  apply exists_pinnedRepresentation_of_action L ρ p hρ hr K.toIntermediateField (π.comp u)
  intro τ
  obtain ⟨g, hg⟩ := hp (u (τ.restrictNormal K))
  refine ⟨ρ.rationalMatrix g * (u (τ.restrictNormal K)).val, ?_, hg⟩
  have hm : ρ.rationalMatrix g ∈ L.dual := by
    rw [← hr]
    exact ⟨g, rfl⟩
  change (ρ.rationalMatrix g, (1 : Γ)) ∈ L.group at hm
  change (ρ.rationalMatrix g * (t (τ.restrictNormal K)).val, τ) ∈ L.group
  rw [ht]
  simpa using L.group.mul_mem hm (hs τ)

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
