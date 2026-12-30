import Langlands.Endoscopy.Weighted.FacetNonTameSupport
import Langlands.Endoscopy.Weighted.FacetInvariantWeights
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetSplitCharacter
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Mathlib.Algebra.Module.Submodule.Union

/-! # Torus conjugation and blocks at a non-tame position -/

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
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G
local notation "μ" => Additive (AlgebraicClosure k)ˣ
local notation "E" => Residues R k

local instance torusAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- Geometric adjoint action in the coordinates of a split chart. -/
def action (S : SplitChart R k) (g : GeometricLie.Points kbar S.G) : Module.End kbar E :=
  S.expand.symm.toLinearMap ∘ₗ adjoint S.G kbar g ∘ₗ S.expand.toLinearMap

/-- Characters with values in the units of the algebraic closure separate rationals. -/
theorem separate (k : Type r) [Field k] {a b : ℚ}
    (h : ∀ χ : ℚ →+ Additive (AlgebraicClosure k)ˣ, χ a = χ b) : a = b := by
  classical
  by_contra hn
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure k))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let t := Additive.ofMul (Units.mk0 c hc.1)
  let := unitsDivisibleBy (AlgebraicClosure k)
  have hi : Function.Injective (zmultiplesHom ℚ (a - b)) := by
    intro m n e
    simp only [zmultiplesHom_apply, zsmul_eq_mul] at e
    exact Int.cast_injective (mul_right_cancel₀ (sub_ne_zero.mpr hn) e)
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom _ hi
    (zmultiplesHom _ t)
  have he : χ (a - b) = t := by
    simpa only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_zsmul] using
      DFunLike.congr_fun hχ (1 : ℤ)
  rw [map_sub, h χ, sub_self] at he
  exact hc.2 (congrArg (fun z : Additive (AlgebraicClosure k)ˣ => z.toMul.val) he.symm)

/-- Scale each root line by the specified unit and fix the toral coordinates. -/
def diagonal (l : R → μ) (Z : E) : E :=
  (Z.1, fun a => ((l a).toMul : kbar) * Z.2 a)

variable (S : SplitChart R k)

theorem action_apply (g : GeometricLie.Points kbar S.G)
    (Z : E) :
    action S g Z = S.expand.symm (adjoint S.G kbar g (S.expand Z)) := rfl

theorem action_surjective (g : GeometricLie.Points kbar S.G)
    : Function.Surjective (action S g) := by
  intro Z
  refine ⟨action S g⁻¹ Z, ?_⟩
  rw [action_apply, action_apply, LinearEquiv.apply_symm_apply, ← Module.End.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, LinearEquiv.symm_apply_apply]

theorem action_injective (g : GeometricLie.Points kbar S.G)
    : Function.Injective (action S g) :=
  S.expand.symm.injective.comp ((adjoint_injective kbar g).comp S.expand.injective)

private theorem torus_of_fixed (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N)
    (h : ∀ X : ToralPoint D kbar, action S g (X, 0) = (X, 0)) :
    ∃ t, g = S.point t := by
  let f : R → Module.Dual kbar (ToralPoint D kbar) := fun a =>
    { toFun := fun X => X (D.datum.root a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex (a : R) : ∃ X, f a X ≠ 0 := by
    refine ⟨corootPoint (k := k) a, ?_⟩
    change corootPoint (k := k) a (D.datum.root a) ≠ 0
    rw [corootPoint, LinearMap.comp_apply, LinearMap.flip_apply, RootPairing.root_coroot_two]
    simpa using two_ne_zero_bar hp hr a
  obtain ⟨X, hX⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hex
  obtain ⟨ξ, hξ, he⟩ := S.toral X
  have hu : IsUnit (S.L.coordinates X (rootDiscriminant kbar S.p.toSplitPinning.rootDatum).val) := by
    let := Fintype.ofFinite S.p.toSplitPinning.rootIndex
    change IsUnit (S.L.coordinates X (∏ i, toralLinear kbar (S.p.toSplitPinning.rootDatum.root i)))
    rw [map_prod]
    refine (Finset.prod_ne_zero_iff.mpr fun j _ => ?_).isUnit
    rw [← S.L.root, S.L.coordinates_apply]
    exact hX _
  let g' := (Lie.affineBaseChangeEquiv k kbar S.G kbar).symm g
  have hg' : adjoint (extG S.G) kbar g' (toralVector S.p.toSplitPinning ξ) =
      toralVector S.p.toSplitPinning ξ := by
    apply (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, ← he]
    unfold g'
    rw [MulEquiv.apply_symm_apply]
    exact S.expand.symm.injective ((h X).trans (S.expand.symm_apply_apply _).symm)
  have hm := GeometricLie.mem_range_of_toralVector_fixed S.p.toSplitPinning
    (weyl_isUnit_of_good_bar S.L hp hr) hξ hu hg'
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hm
  exact ⟨t, (Lie.affineBaseChangeEquiv k kbar S.G kbar).symm_apply_eq.mp ht.symm⟩

private def torusCharacter (t : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    D.X →+ μ := AddMonoidHom.mk'
  (fun x => Additive.ofMul (Lie.characterValue (S.L.weight x) t)) fun x y => by
    apply Additive.toMul.injective
    change Lie.characterValue (S.L.weight (x + y)) t =
      Lie.characterValue (S.L.weight x) t * Lie.characterValue (S.L.weight y) t
    rw [map_add]
    unfold Lie.characterValue
    rw [← map_mul]
    exact congrArg _ (comp_groupHom_add t _ _)

private theorem action_point (t : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) (Z : E) :
    action S (S.point t) Z = diagonal (fun a => torusCharacter S t (D.datum.root a)) Z := by
  obtain ⟨X, z⟩ := Z
  rw [action_apply, S.adjoint_point_expand, LinearEquiv.symm_apply_apply]
  rfl

private theorem action_mul (g : GeometricLie.Points kbar S.G)
    (g' : GeometricLie.Points kbar S.G) (Z : E) :
    action S (g * g') Z = action S g (action S g' Z) := by
  rw [action_apply, action_apply, action_apply, LinearEquiv.apply_symm_apply, map_mul,
    Module.End.mul_apply]

/-- A vector on the indicated root line. -/
def line (k : Type r) [Field k] (a : R) : Residues R k := (0, Pi.single a 1)

/-- All outputs occur in one coset modulo rational numbers of tame denominator. -/
def Coset (p : ℕ) (v : ToralPoint D ℚ) (d : ℚ) (Z : Residues R k) : Prop :=
  ∀ b, Active Z b → ¬ p ∣ (d - coordShift v b).den

/-- A linear operator respects the cosets on the Cartan and on each root line. -/
structure PreservesCosets (v : ToralPoint D ℚ) (T : Module.End kbar E) : Prop where
  cartan : ∀ X, Coset (ringChar k) v 0 (T (X, 0))
  root : ∀ a : R, Coset (ringChar k) v (v (D.datum.root a)) (T (line k a))

/-- Keep the actual supports of all root columns. Allow the toral input to
contribute to every block with tame shift, including the toral output. -/
def edge (v : ToralPoint D ℚ) (T : Module.End kbar E) : Option R → Option R → Prop
  | none, b => ¬ ringChar k ∣ (0 - coordShift v b).den
  | some a, b => Active (T (line k a)) b

theorem edge_tame {T : Module.End kbar E} (hc : PreservesCosets v T) (a b : Option R) (hab : edge v T a b) :
    ¬ ringChar k ∣ (coordShift v a - coordShift v b).den := by
  cases a with
  | none => exact hab
  | some a => exact hc.root a b hab

private theorem exists_active {Z : E} (h : Z ≠ 0) : ∃ b, Active Z b := by
  by_contra hn
  apply h
  refine Prod.ext ?_ (funext fun a => ?_)
  · by_contra h0
    exact hn ⟨none, h0⟩
  · by_contra ha
    exact hn ⟨some a, ha⟩

private theorem line_active (a : R) : Active (line k a) (some a) := by
  simp [Active, line]

/-- Every input block has a related output for the split adjoint action. -/
theorem edge_row (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k)) : ∀ a, ∃ b, edge v (action S g) a b := by
  rintro (_ | a)
  · exact ⟨none, by simpa [edge, coordShift] using hp.1.not_dvd_one⟩
  · apply exists_active (Z := action S g (line k a))
    intro h
    have he := action_injective S g (h.trans (map_zero _).symm)
    exact (line_active (k := k) a) (congrArg (fun Z : E => Z.2 a) he)

private def component (b : Option R) (χ : D.X) : E →ₗ[kbar] kbar where
  toFun Z := match b with
    | none => Z.1 χ
    | some a => Z.2 a
  map_add' _ _ := by cases b <;> rfl
  map_smul' _ _ := by cases b <;> rfl

private theorem active_iff (Z : E) (b : Option R) : Active Z b ↔ ∃ χ, component b χ Z ≠ 0 := by
  cases b with
  | none =>
    change Z.1 ≠ 0 ↔ ∃ χ, Z.1 χ ≠ 0
    constructor
    · intro h
      by_contra! he
      exact h (LinearMap.ext he)
    · rintro ⟨χ, hχ⟩ h
      exact hχ (LinearMap.congr_fun h χ)
  | some a => exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- A nonzero output has a contributing input block. -/
theorem edge_source {T : Module.End kbar E} (hc : PreservesCosets v T) (Z : E)
    (b : Option R) (hb : Active (T Z) b) : ∃ a, Active Z a ∧ edge v T a b := by
  let := Fintype.ofFinite R
  obtain ⟨χ, hχ⟩ := (active_iff _ _).mp hb
  have hsum : Z = (Z.1, 0) + ∑ a : R, Z.2 a • line k a := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [line, Prod.fst_sum]
    · simp [line, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  by_contra hn
  have hn' (a : Option R) (ha : Active Z a) (he : edge v T a b) := hn ⟨a, ha, he⟩
  apply hχ
  rw [hsum]
  rw [map_add, map_sum, map_add, map_sum]
  have htor : component b χ (T (Z.1, 0)) = 0 := by
    by_cases h : Z.1 = 0
    · rw [h, show ((0, 0) : E) = 0 from rfl, map_zero, map_zero]
    · by_contra he
      exact hn' none h (hc.cartan _ b ((active_iff _ _).mpr ⟨χ, he⟩))
  rw [htor, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : Z.2 a = 0
  · simp [h]
  · have he : component b χ (T (line k a)) = 0 := by
      by_contra he
      exact hn' (some a) h ((active_iff (T (line k a)) b).mpr ⟨χ, he⟩)
    rw [map_smul, map_smul, he, smul_zero]

private theorem edge_col (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k)) (hc : PreservesCosets v (action S g)) :
    ∀ b, ∃ a, edge v (action S g) a b := by
  rintro (_ | b)
  · exact ⟨none, by simpa [edge, coordShift] using hp.1.not_dvd_one⟩
  · obtain ⟨Z, hZ⟩ := action_surjective S g (line k b)
    obtain ⟨a, -, ha⟩ := edge_source hc Z (some b) (by rw [hZ]; exact line_active b)
    exact ⟨a, ha⟩

/-- The torus scaling attached to a direction fixes the image of the Cartan.
Conjugating it back thus gives a point of the original torus. -/
theorem conjugate (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hc : PreservesCosets v (action S g))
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
    · have he := hc.cartan X (some a) ha
      have hd := hw a (by simpa [coordShift] using he)
      simp [diagonal, hd]
  obtain ⟨s, hs⟩ := torus_of_fixed S _ hp hr hfix
  refine ⟨torusCharacter S s, fun Z => ?_⟩
  rw [← ht', ← action_point, ← hs, ← action_mul, ← action_mul, mul_inv_cancel_left]

private theorem diagonal_line (l : R → μ) (a : R) :
    diagonal l (line k a) = ((l a).toMul : kbar) • line k a := by
  refine Prod.ext (by simp [diagonal, line]) (funext fun b => ?_)
  by_cases h : b = a
  · subst b
    simp [diagonal, line]
  · simp [diagonal, line, Pi.single_eq_of_ne h]

/-- A single character realizes the output weights on every edge from a root input. -/
theorem character_on_edge (g : GeometricLie.Points kbar S.G)
    (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hc : PreservesCosets v (action S g))
    {w : ToralPoint D ℚ} (hw : Direction R (ringChar k) v w) (χ : ℚ →+ μ) :
    ∃ l : D.X →+ μ, ∀ (a : R) (b : Option R), edge v (action S g) (some a) b →
      l (D.datum.root a) = χ (coordShift w b) := by
  obtain ⟨l, hl⟩ := conjugate S g hp hr hc hw χ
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

include S in
/-- An assignment to the roots which becomes a character upon composition
with every additive map into the multiplicative residue group extends linearly. -/
theorem extend_assignment (q : R → ℚ)
    (hq : ∀ χ : ℚ →+ μ, ∃ l : D.X →+ μ, ∀ a : R, l (D.datum.root a) = χ (q a)) :
    ∃ w : ToralPoint D ℚ, ∀ a : R, w (D.datum.root a) = q a := by
  let : DivisibleBy ℚ ℤ := {
    div := fun a n => a / (n : ℚ)
    div_zero := fun a => by simp
    div_cancel := fun {n} a hn => by
      rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)] }
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_root_eq S.p.toSplitPinning.rootDatum
    S.p.toSplitPinning.base (fun j => q (S.L.index j))
    (fun j => by
      have hn : D.datum.root (S.L.index (S.p.toSplitPinning.rootDatum.reflectionPerm j j)) =
          -D.datum.root (S.L.index j) := by
        apply S.L.weight.injective
        rw [map_neg, S.L.root, S.L.root, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      apply separate k
      intro χ
      obtain ⟨l, hl⟩ := hq χ
      rw [← hl, hn, map_neg, map_neg, hl])
    (fun i j m hm => by
      have hs : D.datum.root (S.L.index m) =
          D.datum.root (S.L.index i) + D.datum.root (S.L.index j) := by
        apply S.L.weight.injective
        rw [map_add, S.L.root, S.L.root, S.L.root]
        exact hm
      apply separate k
      intro χ
      obtain ⟨l, hl⟩ := hq χ
      rw [← hl, hs, map_add, hl, hl, map_add])
  refine ⟨φ.toIntLinearMap.comp S.L.weight.toLinearMap, fun a => ?_⟩
  obtain ⟨j, rfl⟩ := S.L.index.surjective a
  change φ (S.L.weight (D.datum.root (S.L.index j))) = _
  rw [S.L.root, hφ]

/-- Geometric conjugation supplies the pullback condition in addition to the
support conditions coming from the tame value group. -/
theorem compatible (g : GeometricLie.Points kbar S.G)
    [Finite k] (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hc : PreservesCosets v (action S g)) :
    Compatible (ringChar k) v (edge v (action S g)) := by
  refine ⟨edge_row S g hp, edge_col S g hp hc,
    by simpa [edge, coordShift] using hp.1.not_dvd_one, edge_tame hc, ?_⟩
  intro w hw
  choose b hb using fun a : R => edge_row (v := v) S g hp (some a)
  let q := fun a : R => coordShift w (b a)
  obtain ⟨w', hw'⟩ := extend_assignment S q (fun χ => by
    obtain ⟨l, hl⟩ := character_on_edge S g hp hr hc hw χ
    exact ⟨l, fun a => hl a (b a) (hb a)⟩)
  have hz (c : Option R) (hd : ¬ ringChar k ∣ (coordShift v c).den) : coordShift w c = 0 := by
    cases c with
    | none => rfl
    | some a => exact hw a hd
  refine ⟨w', fun a ha => ?_, fun i c hic => ?_⟩
  · rw [hw']
    apply hz
    have hd := edge_tame hc _ _ (hb a)
    have he := not_dvd_den_add (k := k) (r := - (coordShift v (some a) - coordShift v (b a)))
      (s := v (D.datum.root a)) (by rwa [Rat.neg_den]) ha
    rw [coordShift, neg_sub, sub_add_cancel] at he
    exact he
  · cases i with
    | none => exact (hz c (by simpa [edge] using hic)).symm
    | some a =>
      rw [coordShift, hw']
      apply separate k
      intro χ
      obtain ⟨l, hl⟩ := character_on_edge S g hp hr hc hw χ
      exact (hl a (b a) (hb a)).symm.trans (hl a c hic)

end Langlands.Endoscopy.Weighted.Facet.Wild
