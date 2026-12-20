import Langlands.Endoscopy.Weighted.PinnedRootFamily
import Langlands.Endoscopy.Weighted.UnramifiedCoverProof

/-! # Absolute fixed centres in the two elliptic families: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Nonstandard

universe u

section Absolute
variable {k Γ : Type} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ] {π : UnramifiedQuotient k Γ}

/-- Given the fixed centre of every pinning, the absolute fixed centre of a
placed torus is the fixed centre of its own action. -/
theorem TorusPlacedDual.absolute_eq_fixed (h : UnramifiedCoverStatement k Γ)
    {D : BasedDatum.{0,0,0}} (M : TorusPlacedDual D Γ) (m : M.Pinning π) :
    M.absolute m = M.fixed := by
  unfold TorusPlacedDual.absolute TorusPlacedDual.fixed DualTorusPlacement.fixedCenter
  rw [(h π M.datum M.action m).1]

/-- The fixed centres of a placed induction are the absolute ones. -/
theorem PlacedInduction.Pinnings.centers_of (h : UnramifiedCoverStatement k Γ)
    {D : BasedDatum.{0,0,0}} {X : EndoscopicLifts (DualTorus D)} {P : PlacedInduction D Γ X}
    (p : P.Pinnings π) : p.Centers := by
  refine ⟨?_, ?_, ?_, fun q => ?_⟩
  · rw [TorusPlacedDual.absolute_eq_fixed h]; exact P.fixG
  · rw [TorusPlacedDual.absolute_eq_fixed h]; exact P.fixM
  · rw [TorusPlacedDual.absolute_eq_fixed h]; exact P.fixM'
  · rw [TorusPlacedDual.absolute_eq_fixed h]; exact P.fixGs q

end Absolute

/-- `PinnedRootFamilyStatement` follows from `UnramifiedCoverStatement`. -/
theorem pinnedRootFamily_of_unramifiedCover (k Γ : Type) [Field k] [CharZero k]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : UnramifiedCoverStatement k Γ) : PinnedRootFamilyStatement k Γ D K B E := by
  intro π S F p
  have hc := (h π K p.barAction p.G).2.2 B p.scAction p.Gsc p.cover S.j.toIntLinearMap
    p.index p.derived
  exact
    { twisted := p.twisted.centers_of h
      barred := fun L => (p.barred L).centers_of h
      Mε := (S.Mε.absolute_eq_fixed h p.Mε).symm
      R := (S.R.absolute_eq_fixed h p.R).symm
      L := fun L => ((F.bar L).G.absolute_eq_fixed h (p.L L)).symm
      epsilon := fun q l => ((F.eps q l).G.absolute_eq_fixed h (p.epsilon q l)).symm
      coroots := hc.1
      action := hc.2 }

/-- The two full families use exactly the fixed centres of the pinned groups. -/
theorem pinnedRootFamily (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PinnedRootFamilyStatement k Γ D K B E :=
  pinnedRootFamily_of_unramifiedCover k Γ D K B E (unramifiedCover k Γ)

end Langlands.Endoscopy.Weighted
