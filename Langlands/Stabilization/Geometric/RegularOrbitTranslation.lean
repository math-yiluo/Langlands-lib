import Langlands.Stabilization.Geometric.StableOrbitalTests

/-! # Central multiplication on strongly regular stable classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Central multiplication carries conjugate lifts to conjugate lifts, including
when the two points lie on different components. -/
theorem Centre.geometricallyConjugate_mul {k : Type u} [Field k] [CharZero k]
    {M : MultipleGroup k} (Q : Centre M) {i j : M.Index} (z : rationalPoints Q.Z.toGrp)
    {x : (M.component i).points} {y : (M.component j).points}
    (h : M.GeometricallyConjugate x y) :
    M.GeometricallyConjugate (Q.onPoints i z * x) (Q.onPoints j z * y) := by
  intro e he
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hmem : Q.onPoints i z ∈
      (Langlands.GroupScheme.center (M.component i).G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
    rw [← (Q.represents i).2]
    exact ⟨z, rfl⟩
  have hc : (e.ψ i j).toFun (𝟙 _) (a ≫ Q.onPoints j z) = a ≫ Q.onPoints i z := by
    simpa only [Category.assoc] using!
      Q.compatible e he i j (𝟙 _) (a ≫ z)
  rw [MonObj.comp_mul, MonObj.comp_mul, map_mul, hc]
  obtain ⟨g, hg⟩ := isConj_iff.mp (h e he)
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← mul_assoc, (hmem _ a g).symm.eq, mul_assoc, mul_assoc, ← mul_assoc g, hg]

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)}

namespace GlobalCentre

variable (Q : GlobalCentre G)

theorem stableRelated_translatePoint (z : rationalPoints Q.Z.toGrp) {x y : G.Points S}
    (h : Z.StableRelated x y) : Z.StableRelated (Q.translatePoint S z x) (Q.translatePoint S z y) := by
  intro w
  obtain ⟨t, ht⟩ := h w
  refine ⟨t, ?_⟩
  have m := (Q.localCentre w.val).geometricallyConjugate_mul (Q.rationalAt w.val z) ht
  rw [← mul_assoc _ _ (y.2 w), ((Q.localCentre w.val).commute_onPoints (y.1 w) _
    (rationalPoints.map ((Z.localTorus w.val).embed (y.1 w)) t)).eq,
    mul_assoc _ _ (y.2 w)] at m
  exact m

/-- The image of a single orbit in the height domain is the orbit of its
translated representative. -/
theorem translatePoint_orbit (Z : GlobalCentralTorus G) (z : Q.boundedOutside S)
    (j : G.Indices S) (x : Z.domain S j) :
    Q.translatePoint S z.val '' Z.orbit (Z.domain S) j x.val =
      Z.orbit (Z.domain S) j (Q.atIndices S j z.val * x.val) := by
  have eq (t : Z.Points S) (g : Z.domain S j) :
      Q.translatePoint S z.val ⟨j, Z.embedAt S j t * MulAut.conj g.val x.val⟩ =
        ⟨j, Z.embedAt S j t * MulAut.conj g.val (Q.atIndices S j z.val * x.val)⟩ := by
    change Sigma.mk j (Q.atIndices S j z.val * _) = _
    have hc : MulAut.conj g.val (Q.atIndices S j z.val) = Q.atIndices S j z.val := by
      rw [MulAut.conj_apply, ← (Q.commute_atIndices S j z.val g.val).eq, mul_inv_cancel_right]
    rw [map_mul, hc, ← mul_assoc, (Q.commute_atIndices S j z.val _).eq, mul_assoc]
  ext y
  constructor
  · rintro ⟨_, ⟨t, g, rfl⟩, rfl⟩
    exact ⟨t, g, eq t g⟩
  · rintro ⟨t, g, rfl⟩
    exact ⟨_, ⟨t, g, rfl⟩, eq t g⟩

end GlobalCentre

/-- Central multiplication induces a bijection of the ordinary indices
in a strongly regular stable class onto those in another such class. -/
def RegularOrbitTranslationStatement (F : Type u) [Field F] [NumberField F]
    (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S) : Prop :=
  ∃ (δ' : ζ.RegularStableClass S) (e : ↥δ.orbits ≃ ↥δ'.orbits),
    ∀ c : ↥δ.orbits, Q.translatePoint S z.val '' c.val.val = (e c).val.val

end Langlands.Stabilization.Geometric
