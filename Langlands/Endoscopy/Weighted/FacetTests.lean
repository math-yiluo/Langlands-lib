import Langlands.Endoscopy.Weighted.FacetChange
import Langlands.Endoscopy.Weighted.FacetFixedProof
import Langlands.Endoscopy.Weighted.FacetPullbackProof

/-! # Test identities in a common facet model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CommonFacets

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {e N : ℕ}
  (Z : CommonFacets C E w t e) (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Position v)

/-- Inflate one finite test on both rational Lie algebras, by zero outside
of the corresponding lattice. -/
def tests (φ : t.grade v d → ℂ) : (RationalLie.Space C.G → ℂ) × (RationalLie.Space E.G → ℂ) :=
  (fun x => if hx : x ∈ Z.f.lattice v d then
     φ (Z.f.reduce v d t ((Z.model v hv).left.range_eq d).le ⟨x, hx⟩) else 0,
   fun y => if hy : y ∈ Z.g.lattice v d then
     φ (Z.g.reduce v d t ((Z.model v hv).right.range_eq d).le ⟨y, hy⟩) else 0)

/-- The function on the left Lie algebra determines the finite test. -/
theorem tests_left_injective : Function.Injective (fun φ => (Z.tests v d hv φ).1) := by
  intro φ ψ h
  funext a
  obtain ⟨x, rfl⟩ := Z.f.reduce_surjective v d t ((Z.model v hv).left.range_eq d) a
  simpa only [tests, dite_eq_left x.property] using congrFun h x.val

/-- The function on the right Lie algebra also determines the finite test. -/
theorem tests_right_injective : Function.Injective (fun φ => (Z.tests v d hv φ).2) := by
  intro φ ψ h
  funext a
  obtain ⟨x, rfl⟩ := Z.g.reduce_surjective v d t ((Z.model v hv).right.range_eq d) a
  simpa only [tests, dite_eq_left x.property] using congrFun h x.val

/-- At any point of the closure the same filtered projection works for
both fields, whether or not the new point lies in the starting cell. -/
theorem tests_closure (z : ToralPoint D ℚ) (b : ℚ) (hz : t.Position z)
    (hc : CellClosure (cuts R) e (v, d) (z, b)) (φ : t.grade v d → ℂ) :
    Z.tests v d hv φ = Z.tests z b hz
      ((t.allowed v d z b).indicator (φ ∘ t.project v d z b hv hz)) := by
  exact Prod.ext
    ((pullback Z.f e Z.gridded t v d z b hv hz ((Z.model v hv).left.range_eq d).le
      ((Z.model z hz).left.range_eq b).le hc).1.test_eq φ)
    ((pullback Z.g e Z.gridded' t v d z b hv hz ((Z.model v hv).right.range_eq d).le
      ((Z.model z hz).right.range_eq b).le hc).1.test_eq φ)

/-- A single grid and a common upper endpoint for every pair of tests. -/
theorem upper_tests (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    ∃ n : ℕ, 0 < n ∧ ∀ v d (h : t.Admissible v d),
      ∃ (z : ToralPoint D ℚ) (b : ℚ) (hz : t.Upper e v d z b), OnGrid n b ∧
        ∀ φ, Z.tests v d h.1 φ = Z.tests z b hz.1.1
          ((t.allowed v d z b).indicator (φ ∘ t.project v d z b h.1 hz.1.1)) := by
  obtain ⟨n, hn, hu⟩ := fixedGeometry.{i,x,y,r}.1 R e Z.pos
  refine ⟨n, hn, ?_⟩
  intro v d h
  obtain ⟨z, b, hz, hb⟩ := hu hp hr Z.tame t Z.grid v d h
  exact ⟨z, b, hz, hb, Z.tests_closure v d h.1 z b hz.1.1 hz.2.2.1⟩

/-- At an arbitrarily small step the same higher-weight coset gives
exactly the same pair of functions as the projected singleton. -/
theorem nearby_tests (h : t.Admissible v d) (m : D.X →ₗ[ℤ] ℤ) (hm : t.Direction m)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ ¬ ringChar k ∣ δ.den ∧
      ∃ h' : t.Admissible (step v m δ) (d + 2 * δ),
        CellClosure (cuts R) e (step v m δ, d + 2 * δ) (v, d) ∧
        ∀ X : t.grade v d, t.weightTwo v d m X →
          Z.tests v d h.1 (((fun u => X + u) '' t.higher v d m).indicator (fun _ => 1)) =
          Z.tests (step v m δ) (d + 2 * δ) h'.1
            (({t.project (step v m δ) (d + 2 * δ) v d h'.1 h.1 X} : Set _).indicator (fun _ => 1)) := by
  obtain ⟨δ, hδ, hl, hd, h', hc, hm'⟩ :=
    Z.nearby v d fixedGeometry.2 pullback pullback h m hm ε hε
  refine ⟨δ, hδ, hl, hd, h', hc, ?_⟩
  intro X hx
  exact Prod.ext (hm' X hx).1.test_eq (hm' X hx).2.test_eq

variable {Z v d} {L : Chart S P} {L' : Chart S Q} {h : S ⊆ R} {j : L.G ⟶ C.G}
  {j' : L'.G ⟶ E.G} {s : Transport S k} {e' : ℕ} {z : ToralPoint D ℚ}

theorem Restricts.tests {Y : CommonFacets L L' w s e} (H : Z.Restricts Y h j j')
    (hv : t.Position v) (φ : t.grade v d → ℂ) :
    Y.tests v d (H.transport.position hv) (φ ∘ H.transport.includeGrade v d) =
    ((Z.tests v d hv φ).1 ∘ Lie.targetMapLinear j F, (Z.tests v d hv φ).2 ∘ Lie.targetMapLinear j' F') := by
  refine Prod.ext (funext fun X => ?_) (funext fun X => ?_)
  · exact (H.left.pullback_test H.transport v d ((Z.model v hv).left.range_eq d).le
      ((Y.model v (H.transport.position hv)).left.range_eq d).le φ X).symm
  · exact (H.right.pullback_test H.transport v d ((Z.model v hv).right.range_eq d).le
      ((Y.model v (H.transport.position hv)).right.range_eq d).le φ X).symm

theorem Embeds.tests {Y : CommonFacets L L' w s e'} {n : rationalPoints C.G} {n' : rationalPoints E.G}
    {τ : s.grade z d →+ t.grade v d} (H : Z.Embeds Y j j' n n' τ)
    (hv : t.Position v) (hz : s.Position z) (φ : t.grade v d → ℂ) :
    Y.tests z d hz (φ ∘ τ) =
    (fun X => (Z.tests v d hv φ).1 (n⁻¹ • Lie.targetMapLinear j F X),
      fun Y => (Z.tests v d hv φ).2 (n'⁻¹ • Lie.targetMapLinear j' F' Y)) := by
  refine Prod.ext (funext fun X => ?_) (funext fun X => ?_)
  · exact (H.left.pullback ((Z.model v hv).left.range_eq d).le
      ((Y.model z hz).left.range_eq d).le φ X).symm
  · exact (H.right.pullback ((Z.model v hv).right.range_eq d).le
      ((Y.model z hz).right.range_eq d).le φ X).symm

end Langlands.Endoscopy.Weighted.Facet.CommonFacets
