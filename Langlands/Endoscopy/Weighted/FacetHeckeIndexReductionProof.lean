import Langlands.Endoscopy.Weighted.FacetHeckeResidual
import Langlands.Endoscopy.Weighted.FacetHeckeTwisted
import Langlands.Endoscopy.Weighted.FacetHeckeWalls
import Langlands.Endoscopy.Weighted.FacetHeckeIndexReductionStatement
import Langlands.Endoscopy.Weighted.FacetWallSeparation

/-! # Common Hecke indices of a graded translation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ c₀ p : ToralPoint D ℚ} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Each regular position belongs to the image of the base alcove by a common motion. -/
theorem Inherited.exists_alcove_index (Y : Inherited t S W v₀ e P)
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hStep : AlcoveStepStatement.{i,x,y,r,u,w})
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hc : t.Regular c₀) (hcl : t.InClosure v₀ c₀)
    (hp : t.Regular p) : ∃ n : t.iwahoriWeyl v₀, t.SameAlcove (n.val c₀) p := by
  let d (z : ToralPoint D ℚ) :=
    Nat.card {H : Set (ToralPoint D ℚ) // t.IsWall H ∧ Separates H c₀ z}
  suffices ∀ j : ℕ, ∀ z, t.Regular z → d z = j →
      ∃ n : t.iwahoriWeyl v₀, t.SameAlcove (n.val c₀) z from this _ p hp rfl
  intro j
  induction j with
  | zero =>
    intro z hz hd
    refine ⟨1, fun H hH hinter => ?_⟩
    have hpos : 0 < d z := Nat.card_pos_iff.mpr
      ⟨⟨⟨H, hH, hc.2 H hH, hz.2 H hH, hinter⟩⟩,
        (Y.realizes.finite_separating_walls hc.1 hz.1).to_subtype⟩
    exact hpos.ne' hd
  | succ j ih =>
    intro z hz hd
    have hpos : 0 < d z := hd.symm ▸ Nat.succ_pos j
    obtain ⟨s, -, hs⟩ := hStep hN hD he h₀ hc hcl Y hz hpos
    obtain ⟨g, -, hg⟩ := (hL hN hD he h₀ Y).1 s
    have hz' := (hg.regular_iff Y.realizes Y.f hz.1).mpr hz
    obtain ⟨n, hn⟩ := ih (s.val z) hz' (Nat.succ.inj (hs.symm.trans hd))
    have h := (hg.inverse.sameAlcove_iff Y.realizes Y.f
      (Transport.position_iwahoriWeyl n hc.1) hz'.1).mpr hn
    change t.SameAlcove (s.val.symm (n.val c₀)) (s.val.symm (s.val z)) at h
    rw [Equiv.symm_apply_apply] at h
    exact ⟨s⁻¹ * n, h⟩

/-- Construct the index data from the lattice, lifting and alcove step theorems. -/
theorem heckeIndexReduction : HeckeIndexReductionStatement.{i,x,y,r,u,w} := by
  intro hA hL hStep D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v v' N
    hN hD he h₀ hv hv' Y Z U J b τ m hm hb
  obtain ⟨c₀, hc⟩ := J.exists_adapted h₀
  obtain ⟨p₁, hp₁⟩ := Y.realizes.exists_lowerAlcove h₀ hv
  obtain ⟨p', hp'⟩ := Y.realizes.exists_lowerAlcove h₀ hv'
  obtain ⟨n, h, x, hn, hx, hroot, hheight⟩ := U.exists_index_lift hA hL hN hD he h₀ hv hv'
    hp₁.1 hp₁.2.1 hp'.1 hp'.2.1 hm.bounds hb
  obtain ⟨p₂, hp₂⟩ := Y.realizes.exists_twistedAlcove h₀ hv hc n
  obtain ⟨n', hn', hmaps⟩ := U.exists_residual_indices hA hL hN hD he h₀ hv
    hp₂.1 hp₂.2.1 hp₁.1 hp₁.2.1 hn x hx hm
  obtain ⟨n₁, hn₁⟩ := Y.exists_alcove_index hL hStep hN hD he h₀ hc.1 hc.2.1 hp₁.1
  obtain ⟨n₂, hn₂⟩ := Y.exists_alcove_index hL hStep hN hD he h₀ hc.1 hc.2.1 hp₂.1
  obtain ⟨n₄, n₅, ht, heq, hf⟩ := Y.realizes.translation_mul_spherical h₀ (n * n₂)
  exact ⟨c₀, n, n', n₁, n₂, n₅, (n * n₂).val v₀ - v₀, hc,
    ⟨hroot, hn', ⟨n₄, ht, heq, hf⟩, p₁, p₂, hp₁, hn₁, hp₂, hn₂, hmaps⟩, hheight⟩

end Langlands.Endoscopy.Weighted.Facet
