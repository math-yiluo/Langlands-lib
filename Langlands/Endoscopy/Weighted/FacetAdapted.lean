import Langlands.Endoscopy.Weighted.FacetGrading
import Langlands.Endoscopy.Weighted.FacetPullback

/-! # Adapted cocharacters in the common grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Residual

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v : ToralPoint D ℚ} {M : Residual t v}

local notation "base" => Spec (CommRingCat.of k)

/-- Cocharacters of a maximal split torus of the connected fixed group
    give invariant integral directions with the specified weight subspaces. -/
def Grading.Split (L : M.Grading) : Prop :=
  ∃ (S : CommGroupScheme base) (s : S.toGrp ⟶ identityComponent L.C),
    IsMaximalSplitTorus s ∧ ∀ ν : (Gm base).toGrp ⟶ S.toGrp,
      ∃ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) ∧
        ∀ (d : ℚ) (X : t.grade v d),
          (L.lie d X ∈ weightSpace (ν ≫ s ≫ identityComponentι L.C ≫ L.j)
            (Gm.powerHom base 2) ↔ t.weightTwo v d w X) ∧
          (L.lie d X ∈ weightAtLeast (ν ≫ s ≫ identityComponentι L.C ≫ L.j) 3 ↔
            X ∈ t.higher v d w)

/-- After a common conjugation, the element has weight two and its
    entire translate by higher weights belongs to its orbit. -/
def Raises (M : Residual t v) (d : ℚ) (X : t.grade v d) : Prop :=
  ∃ (g : M.H) (w : D.X →ₗ[ℤ] ℤ), t.Direction w ∧ t.weightTwo v d w (g • X) ∧
    ∀ Z ∈ t.higher v d w, ∃ h : M.H, h • (g • X) = g • X + Z

theorem raises_zero (M : Residual t v) (d : ℚ) : M.Raises d 0 := by
  refine ⟨1, 0, fun _ _ => rfl, ?_, ?_⟩
  · rw [one_smul]
    exact ⟨rfl, fun _ _ => rfl⟩
  · intro Z hZ
    have hz : Z = 0 := Subtype.ext (Prod.ext hZ.1 (funext fun a => hZ.2 a (by simp)))
    exact ⟨1, by rw [one_smul, one_smul, hz, add_zero]⟩

/-- Transfer finite-field raising through the equivariant Lie embeddings. -/
theorem Grading.Split.raises [Finite k] {L : M.Grading} (hL : L.Split)
    (hRaise : GradedNilpotentRaisingStatement.{r}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {d : ℚ} {X : t.grade v d} (hX : L.Nilpotent d X) : M.Raises d X := by
  by_cases hx : X = 0
  · rw [hx]
    exact raises_zero M d
  obtain ⟨n, hn⟩ := L.support d X hx
  obtain ⟨S, s, hs, hμ⟩ := hL
  obtain ⟨g, ν, hg, hh⟩ := hRaise k L.G L.reductive N hp (L.rank.trans (by exact_mod_cast hr))
    L.m L.unit L.a L.C L.j L.fixed L.closed S s hs (n : ZMod L.m) (L.lie d X)
    (L.mem_grade hn X) hX
  obtain ⟨w, hinv, he⟩ := hμ ν
  refine ⟨L.connected g, w, ?_, ?_, ?_⟩
  · intro τ a
    rw [← t.root, hinv]
  · apply (he d _).1.mp
    rw [L.connected_smul]
    exact hg
  · intro Z hZ
    obtain ⟨h, hact⟩ := hh (L.lie d Z) ⟨L.mem_grade hn Z, (he d Z).2.mpr hZ⟩
    refine ⟨L.connected h, L.injective d ?_⟩
    rw [map_add, L.connected_smul, L.connected_smul]
    exact hact

end Langlands.Endoscopy.Weighted.Facet.Residual
