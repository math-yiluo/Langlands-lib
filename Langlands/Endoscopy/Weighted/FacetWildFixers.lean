import Langlands.Endoscopy.Weighted.FacetWildNearby
import Langlands.Endoscopy.Weighted.FacetFixerStepIndex
import Langlands.Endoscopy.Weighted.FacetImageMatch
import Langlands.Endoscopy.Weighted.FacetPullbackProof

/-! # Comparing full fixers by their support on leading terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]
  {v w : ToralPoint D ℚ} {t : Transport R k} {d s : ℚ} {e N : ℕ}

/-- Equality at a single coordinate, counting the whole toral summand as one. -/
def EqualAt (Z Y : Residues R k) : Option R → Prop
  | none => Z.1 = Y.1
  | some a => Z.2 a = Y.2 a

theorem equal_of_forall {Z Y : Residues R k} (h : ∀ a, EqualAt Z Y a) : Z = Y :=
  Prod.ext (h none) (funext fun a => h (some a))

theorem sub_zero_iff (Z Y : Residues R k) (a : Option R) :
    EqualAt (Z - Y) 0 a ↔ EqualAt Z Y a := by
  cases a <;> simp [EqualAt, sub_eq_zero]

private theorem allowed_iff (Z : t.grade v d) : Z ∈ t.allowed w s v d ↔
    ∀ a : Option R, cuts R a (v, d) < cuts R a (w, s) → EqualAt Z.val 0 a := by
  constructor
  · rintro ⟨ht, hr⟩ (_ | a)
    · exact ht
    · exact hr a
  · exact fun h => ⟨h none, fun a => h (some a)⟩

theorem change_eq_iff (v w : ToralPoint D ℚ) (d s : ℚ) (a : Option R) :
    changeAt v w a = s - d ↔ cuts R a (v, d) = cuts R a (w, s) := by
  rw [changeAt, cut_eq, cut_eq]
  constructor <;> intro h <;> linarith

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {f : C.Coordinates} {b : Words W} {g : rationalPoints C.G}

/-- A zero input on an entire level of the displacement forces a zero output
on that level, at every depth. -/
def Preserves (f : C.Coordinates) (v w : ToralPoint D ℚ) (g : rationalPoints C.G) : Prop :=
  ∀ (d : ℚ) (X X' : f.lattice v d), X'.val = g • X.val → ∀ a : Option R,
    (∀ c : Option R, changeAt v w c = changeAt v w a → EqualAt (f.leading v d X) 0 c) →
    EqualAt (f.leading v d X') 0 a

theorem Preserves.congr (h : Preserves f v w g) {X X' Y Y' : f.lattice v d}
    (hx : X'.val = g • X.val) (hy : Y'.val = g • Y.val) (a : Option R)
    (he : ∀ c : Option R, changeAt v w c = changeAt v w a →
      EqualAt (f.leading v d X) (f.leading v d Y) c) :
    EqualAt (f.leading v d X') (f.leading v d Y') a := by
  rw [← sub_zero_iff, ← map_sub]
  refine h d (X - Y) (X' - Y') ?_ a ?_
  · change X'.val - Y'.val = g • (X.val - Y.val)
    rw [rationalAdjoint_sub, hx, hy]
  · intro c hc
    rw [map_sub, sub_zero_iff]
    exact he c hc

private theorem Preserves.allowed (h : Preserves f v w g) {X X' : f.lattice v d}
    (hx : X'.val = g • X.val) (hd : (f.leading v d).range ≤ t.grade v d)
    (hs : f.reduce v d t hd X ∈ t.allowed w s v d) :
    f.reduce v d t hd X' ∈ t.allowed w s v d := by
  rw [allowed_iff] at hs ⊢
  intro a ha
  apply h d X X' hx a
  intro c hc
  apply hs c
  rw [changeAt, changeAt] at hc
  rw [cut_eq, cut_eq] at ha ⊢
  linarith

private theorem Preserves.moves (h : Preserves f v w g) (hg : g ∈ C.fixer v)
    (hc : C.Realizes t) (hv : t.Position v) (he : 0 < e) (hf : f.Gridded e) (hn : Near R e v w)
    (X : RationalLie.Space C.G) (hx : X ∈ f.lattice w s) : g • X ∈ f.lattice w s := by
  obtain ⟨d, hd⟩ := hn.noCrossing.exists_cut he s
  obtain ⟨hle, hdet⟩ := hf.detect hd (hc.leading_range d hv f).le
  let Y : f.lattice v d := ⟨X, hle hx⟩
  let Y' : f.lattice v d := ⟨g • X, f.smul_mem_lattice hg Y.property⟩
  exact (hdet Y').mpr (h.allowed (X := Y) (X' := Y') rfl (hc.leading_range d hv f).le
    ((hdet Y).mp hx))

/-- The support condition for the action and its inverse implies membership
in the nearby full fixer. -/
theorem fixes_nearby (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (hc : C.Realizes t) (hv : t.Position v) (hw : t.Position w)
    (he : 0 < e) (hf : f.Gridded e) (hn : Near R e v w) (hg : g ∈ C.fixer v)
    (h : Preserves f v w g) (hi : Preserves f v w g⁻¹) : g ∈ C.fixer w := by
  change C.Fixes w g
  refine (FixesRational.fixesRational hp hr hb hc hw g).mpr
    ⟨((C.fixes_iff v g).mp hg).1, fun s X => ?_⟩
  rw [f.splitBound_iff, f.splitBound_iff]
  refine ⟨fun hx => ?_, h.moves hg hc hv he hf hn X⟩
  simpa only [inv_smul_smul] using hi.moves (inv_mem hg) hc hv he hf hn (g • X) hx

private theorem withTop_iff {a b : ℚ} {q : WithTop ℚ}
    (hq : ∀ z : ℚ, q = z → OnGrid e z)
    (h : ∀ z : ℚ, OnGrid e z → (a ≤ z ↔ b ≤ z)) :
    (a : WithTop ℚ) ≤ q ↔ (b : WithTop ℚ) ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => simp
  | coe z => simpa only [WithTop.coe_le_coe] using h z (hq z rfl)

/-- The nearby full fixer is contained in the original one. Strict comparisons
persist, so each original lattice is a lattice for the new filtration. -/
theorem fixes_original (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (hc : C.Realizes t) (hv : t.Position v)
    (he : 0 < e) (hf : f.Gridded e) (hn : Near R e v w) (hg : g ∈ C.fixer w) : g ∈ C.fixer v := by
  change C.Fixes v g
  refine (FixesRational.fixesRational hp hr hb hc hv g).mpr
    ⟨((C.fixes_iff w g).mp hg).1, fun d X => ?_⟩
  obtain ⟨s, hs⟩ := hn.equal_cut he d
  have eq (Z : RationalLie.Space C.G) : Z ∈ f.lattice v d ↔ Z ∈ f.lattice w s := by
    rw [f.mem_lattice, f.mem_lattice]
    exact and_congr (forall_congr' fun χ => withTop_iff (hf.1 Z χ) (hs none))
      (forall_congr' fun a => withTop_iff (hf.2 Z a) (hs (some a)))
  rw [f.splitBound_iff, f.splitBound_iff, eq, eq, ← f.splitBound_iff, ← f.splitBound_iff,
    C.extend_smul]
  exact ((C.fixes_iff w g).mp hg).2 s _

end Langlands.Endoscopy.Weighted.Facet.Wild
