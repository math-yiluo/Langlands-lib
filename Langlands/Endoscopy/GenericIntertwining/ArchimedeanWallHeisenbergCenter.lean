import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergPlane
import Langlands.LocalFactor.RealBlockRankOne

/-! # The central character of a multipliable unitary weight -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.WeightChain

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot ClassicalAdjoint
open ArchimedeanClassical (component)
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open private read_surjective singleton from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergAdjoint
open scoped _root_.Matrix Classical

variable {n : ℕ} {L : Levi .linear n} {β : Weight n} (c : WeightChain L β)
  (ht : Twist.unitary.Fits L) (φ : ClassicalAdjoint.Parameter L .unitary component)

local notation "ξ" => fun i => restrict L (ClassicalAdjoint.weight Kind.linear n i)
local notation "V" => fun γ => WeilDeligneRepresentation.toFiniteRepresentation
  (constituent component_square ht φ γ)
local notation "readM" => constituentRead component_square ht φ

/-- Reading the unique matrix entry gives coordinates on the double weight. -/
def centerCoordinate : V (β + β) ≃ₗ[ℂ] ℂ := by
  let f : V (β + β) →ₗ[ℂ] ℂ :=
    { toFun := fun x => readM (β + β) x c.i c.k
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    apply constituentRead_injective component_square ht φ (β + β)
    ext a b
    by_cases he : ξ a - ξ b = β + β
    · obtain ⟨rfl,rfl⟩ := (c.center a b).mp he
      exact h
    · have hz (x : V (β + β)) : readM (β + β) x a b = 0 := by
        by_contra hx
        exact he ((show Supported ξ (β + β) (readM (β + β) x) from x.property) a b hx)
      rw [hz,hz]
  · intro u
    have hX : Supported ξ (β + β) (Matrix.single c.i c.k u) := by
      intro a b hab
      apply (c.center _ _).mpr
      by_contra h
      exact hab (Matrix.single_apply_of_ne _ _ _ _ _ (fun e => h ⟨e.1.symm,e.2.symm⟩))
    obtain ⟨x,hx⟩ := read_surjective ht φ _ hX
    refine ⟨x, ?_⟩
    change readM (β + β) x c.i c.k = u
    rw [hx, Matrix.single_apply_same]

include c in
theorem center_rank : (V (β + β)).rank = 1 :=
  (c.centerCoordinate ht φ).finrank_eq.trans (Module.finrank_self ℂ)

variable {W : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil}
  (C : RealPresentation W)

include c in
theorem exists_center_character (hw : W.val = V (β + β)) :
    ∃ η : RealCharacterData, C.blocks = [.character η] := by
  apply Langlands.Global.RankinSelbergGlobal.RealRankZero.eq_singleton_of_realRank_eq_one
  rw [← C.rank_eq, hw]
  exact c.center_rank ht φ

/-- The real character specified by any presentation of the double weight. -/
def centerCharacter (hw : W.val = V (β + β)) : RealCharacterData := (c.exists_center_character ht φ C hw).choose

theorem center_blocks (hw : W.val = V (β + β)) : C.blocks = [.character (c.centerCharacter ht φ C hw)] :=
  (c.exists_center_character ht φ C hw).choose_spec

/-- The pinned commutator in induced coordinates and the given center presentation. -/
def bracket (hw : W.val = V (β + β)) {χ : ComplexCharacterData}
    (hχ : ∀ z, (χ.character z : ℂ) = c.ratio φ (RealWeil.ofComplex z)) :
    WeilBracket χ (c.centerCharacter ht φ C hw) :=
  WeilBracket.ofAdjoint ht φ (β := β) (χ := χ) (η := c.centerCharacter ht φ C hw)
    (c.planeEquivalence ht φ hχ) (by rw [← hw]; exact singleton C (c.center_blocks ht φ C hw))
    c.first c.second c.distinct

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.WeightChain
