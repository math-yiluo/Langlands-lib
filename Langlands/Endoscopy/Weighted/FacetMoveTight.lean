import Langlands.Endoscopy.Weighted.FacetMoveSupport

/-! # Pulling back displacements across a move -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {p N : ℕ} {v u : ToralPoint D ℚ}

local notation "kbar" => AlgebraicClosure k
local notation "μ" => Additive (AlgebraicClosure k)ˣ
local notation "E" => Residues R k

open private torus_of_fixed torusCharacter action_point action_mul diagonal_line active_iff component
  from Langlands.Endoscopy.Weighted.FacetNonTameTorus

attribute [local instance] torusAffineBaseChange

variable (S : SplitChart R k)

/-- In a move between different positions only the Cartan column needs to
be controlled in order to conjugate the scaling torus. -/
private theorem conjugate_of_cartan (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hc : ∀ X, Coset (ringChar k) v 0 (action S g (X, 0)))
    {w : ToralPoint D ℚ} (hw : Direction R (ringChar k) v w) (χ : ℚ →+ μ) :
    ∃ l : D.X →+ μ, ∀ Z : E, diagonal (fun a => χ (w (D.datum.root a))) (action S g Z) =
      action S g (diagonal (fun a => l (D.datum.root a)) Z) := by
  obtain ⟨t, ht⟩ := exists_torus_characterValue_eq S.p.toSplitPinning.isSplitTorus
    ((χ.comp w.toAddMonoidHom).comp S.L.weight.symm.toLinearMap.toAddMonoidHom)
  have ht' (Z : E) : action S (S.point t) Z = diagonal (fun a => χ (w (D.datum.root a))) Z := by
    rw [action_point]
    congr 1
    funext a
    apply Additive.toMul.injective
    change Lie.characterValue (S.L.weight (D.datum.root a)) t = (χ (w (D.datum.root a))).toMul
    rw [ht]
    change (χ (w (S.L.weight.symm (S.L.weight (D.datum.root a))))).toMul = _
    rw [LinearEquiv.symm_apply_apply]
  have hfix (X : ToralPoint D kbar) :
      action S (g⁻¹ * (S.point t * g)) (X, 0) = (X, 0) := by
    apply action_injective S g
    rw [← action_mul, mul_inv_cancel_left, action_mul, ht']
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : (action S g (X, 0)).2 a = 0
    · simp [diagonal, ha]
    · have he := hc X (some a) ha
      have hd := hw a (by simpa [coordShift] using he)
      simp [diagonal, hd]
  obtain ⟨s, hs⟩ := torus_of_fixed S _ hp hr hfix
  refine ⟨torusCharacter S s, fun Z => ?_⟩
  rw [← ht', ← action_point, ← hs, ← action_mul, ← action_mul, mul_inv_cancel_left]

private theorem character_of_cartan (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hc : ∀ X, Coset (ringChar k) v 0 (action S g (X, 0)))
    {w : ToralPoint D ℚ} (hw : Direction R (ringChar k) v w) (χ : ℚ →+ μ) :
    ∃ l : D.X →+ μ, ∀ (a : R) (b : Option R), edge v (action S g) (some a) b →
      l (D.datum.root a) = χ (coordShift w b) := by
  obtain ⟨l, hl⟩ := conjugate_of_cartan S g hp hr hc hw χ
  refine ⟨l, fun a b hab => ?_⟩
  have he := hl (line k a)
  rw [diagonal_line, map_smul] at he
  obtain ⟨ψ, hψ⟩ := (active_iff (action S g (line k a)) b).mp hab
  have e := congrArg (component b ψ) he.symm
  rw [map_smul, smul_eq_mul] at e
  apply Additive.toMul.injective
  apply Units.ext
  apply mul_right_cancel₀ hψ
  rw [e]
  cases b with
  | none => simp [component, diagonal, coordShift]
  | some a => rfl

/-- The relation can use a different value at each end of an edge. For
pullback it suffices that its shift differences be tame and that its root
edges occur in the support of the residue action. -/
theorem pull_of_action (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {w : ToralPoint D ℚ} {J : Option R → Option R → Prop}
    (hc : ∀ X, Coset (ringChar k) w 0 (action S g (X, 0)))
    (hs : ∀ a : R, ∀ b, J (some a) b → Active (action S g (line k a)) b)
    (hrow : ∀ a, ∃ b, J a b)
    (ht : ∀ a b, J a b → ¬ ringChar k ∣ (coordShift v a - coordShift w b).den)
    (y : ToralPoint D ℚ) (hy : Vanishes R (ringChar k) w y) :
    ∃ x, Vanishes R (ringChar k) v x ∧ ∀ a b, J a b → coordShift x a = coordShift y b := by
  have hy' : Direction R (ringChar k) w y := fun a => hy (some a)
  choose b hb using fun a : R => hrow (some a)
  let z := fun a : R => coordShift y (b a)
  obtain ⟨x, hx⟩ := extend_assignment S z (fun χ => by
    obtain ⟨l, hl⟩ := character_of_cartan S g hp hr hc hy' χ
    exact ⟨l, fun a => hl a (b a) (hs a _ (hb a))⟩)
  refine ⟨x, ?_, ?_⟩
  · rintro (_ | a) ha
    · rfl
    · rw [coordShift, hx]
      apply hy
      simpa using primeDen_sub hp.1 ha (ht _ _ (hb a))
  · rintro (_ | a) c hac
    · exact (hy c (by simpa [coordShift] using ht _ _ hac)).symm
    · rw [coordShift, hx]
      apply separate k
      intro χ
      obtain ⟨l, hl⟩ := character_of_cartan S g hp hr hc hy' χ
      exact (hl a (b a) (hs a _ (hb a))).symm.trans (hl a c (hs a _ hac))

end Langlands.Endoscopy.Weighted.Facet.Wild

namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Wild
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k}
  {v w : ToralPoint D ℚ} {t : Transport R k} {e N : ℕ}

/-- Tight entries of a move between positions form a link. -/
theorem tight_link (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (M : C.OriginModel S) {q : GeometricLie.Points (SeparableClosure F) C.G}
    (hq : ∀ σ ∈ B.tameField.fixingSubgroup, σ • q = q)
    (hf : Sends C q v w) (hb : Sends C q⁻¹ w v)
    (hg : Grid C e q) (he : ¬ ringChar k ∣ e) :
    Link (ringChar k) v w (Tight C q v w) := by
  have tor : Tight C q v w none none := .inl ⟨rfl, rfl⟩
  have row (a : Option R) : ∃ b, Tight C q v w a b := by
    cases a with
    | none => exact ⟨none, tor⟩
    | some a =>
      obtain ⟨b, h, -⟩ := contact hf hb a
      exact ⟨b, h⟩
  refine ⟨row, ?_, tor, hg.tame he, ?_⟩
  · rintro (_ | a)
    · exact ⟨none, tor⟩
    · obtain ⟨b, -, h⟩ := contact hb (by rw [inv_inv]; exact hf) a
      exact ⟨b, by rwa [inv_inv] at h⟩
  · obtain ⟨g, hc, hs⟩ := exists_action hp hr ht M hq hf hb hg he
    exact pull_of_action S g hp hr hc hs row (hg.tame he)

end Langlands.Endoscopy.Weighted.Facet.Move
