import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.GroupScheme.Lie.Functoriality

/-! # Restriction of tame coordinates, lattices and leading terms: proof

`subsystemLatticeStatement` proves `SubsystemLatticeStatement`. For a compatible
pair of charts, the tame coordinates of the image of a rational vector of the
subgroup are those of the vector itself, extended by zero on the omitted roots
(`Chart.Restricts.coords_targetMap`). The weak and strict lattices and the leading
terms are defined coordinatewise, and a zero coordinate lies in every filtration
piece, strictly beyond every bound, with zero reduction. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Insert

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I}

/-- Extension by zero commutes with a coefficientwise map preserving zero. -/
theorem insertRoots_comp (h : S ⊆ R) {L M : Type*} [Zero L] [Zero M] (φ : L → M)
    (hφ : φ 0 = 0) (z : S → L) (a : R) :
    insertRoots h (fun b => φ (z b)) a = φ (insertRoots h z a) := by
  by_cases ha : a.val ∈ S
  · simp only [insertRoots, ha, ↓reduceDIte]
  · simp only [insertRoots, ha, ↓reduceDIte, hφ]

/-- A coordinatewise condition holding at zero holds for the extension by zero
precisely when it holds on the retained roots. -/
theorem forall_insertRoots (h : S ⊆ R) {L : Type*} [Zero L] (z : S → L) {p : R → L → Prop}
    (h0 : ∀ a : R, a.val ∉ S → p a 0) :
    (∀ a : R, p a (insertRoots h z a)) ↔ ∀ a : S, p (Set.inclusion h a) (z a) := by
  constructor
  · intro H a
    have e := H (Set.inclusion h a)
    simp only [insertRoots, Subtype.coe_prop, ↓reduceDIte] at e
    exact e
  · intro H a
    by_cases ha : a.val ∈ S
    · have e := H ⟨a.val, ha⟩
      simp only [insertRoots, ha, ↓reduceDIte]
      exact e
    · simp only [insertRoots, ha, ↓reduceDIte]
      exact h0 a ha

end Insert

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {E : Chart S P} {h : S ⊆ R} {j : E.G ⟶ C.G}

local notation "K" => SeparableClosure F

/-- The tame coordinates of the image of a rational vector are its own
coordinates, extended by zero on the omitted roots. -/
theorem Chart.Restricts.coords_targetMap (hr : C.Restricts E h j) (f : C.Coordinates)
    (b : E.Coordinates) (X : RationalLie.Space E.G) :
    f.coords (Lie.targetMapLinear j F X) = ((b.coords X).1, insertRoots h (b.coords X).2) := by
  have hf := f.spec (Lie.targetMapLinear j F X)
  have hb := congrArg (Lie.targetMapLinear j K) (b.spec X)
  rw [hr.expand] at hb
  have hn : Lie.targetMapLinear j K (GeometricLie.extend K E.G X).val =
      (GeometricLie.extend K C.G (Lie.targetMapLinear j F X)).val :=
    lieKernelHomLinear_map j (Algebra.ofId F K) X
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (C.expand.injective (hf.trans (hn.symm.trans hb.symm)))
  refine Prod.ext ?_ ?_
  · exact LinearMap.ext fun χ => Subtype.ext (LinearMap.congr_fun h₁ χ)
  · funext a
    apply Subtype.ext
    have e : (((f.coords (Lie.targetMapLinear j F X)).2 a : B.tameField) : K) =
        insertRoots h (fun c => (((b.coords X).2 c : B.tameField) : K)) a := congrFun h₂ a
    rw [insertRoots_comp h (fun w : B.tameField => (w : K)) rfl] at e
    exact e

/-- The coordinate comparison, the pullback of the weak and strict lattices and
the extension by zero of leading terms, for every compatible pair of charts. -/
theorem subsystemLatticeStatement : SubsystemLatticeStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C E h j hr f b
  have hc := hr.coords_targetMap f b
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro v d X
    rw [Chart.Coordinates.mem_lattice, Chart.Coordinates.mem_lattice, hc]
    refine and_congr Iff.rfl ?_
    exact forall_insertRoots h (b.coords X).2
      (p := fun a w => (rootDepth v d a : WithTop ℚ) ≤ P.graded.val w)
      (fun a _ => by simp)
  · intro v d X
    rw [Chart.Coordinates.mem_strict, Chart.Coordinates.mem_strict, hc]
    refine and_congr Iff.rfl ?_
    exact forall_insertRoots h (b.coords X).2
      (p := fun a w => (rootDepth v d a : WithTop ℚ) < P.graded.val w)
      (fun a _ => by simp)
  · intro v d X
    refine Prod.ext ?_ ?_
    · refine LinearMap.ext fun χ => ?_
      change P.graded.reduce d (f.toralPiece v d _ χ) = P.graded.reduce d (b.toralPiece v d X χ)
      apply congrArg
      apply Subtype.ext
      change (f.coords (Lie.targetMapLinear j F X.val)).1 χ = (b.coords X.val).1 χ
      rw [hc]
    · funext a
      change P.graded.reduce (rootDepth v d a) ⟨(f.coords (Lie.targetMapLinear j F X.val)).2 a, _⟩ =
        insertRoots h (fun a => P.graded.reduce (rootDepth v d a) ⟨(b.coords X.val).2 a, _⟩) a
      by_cases ha : a.val ∈ S
      · simp only [insertRoots, ha, ↓reduceDIte]
        apply congrArg
        apply Subtype.ext
        change (f.coords (Lie.targetMapLinear j F X.val)).2 a = (b.coords X.val).2 ⟨a.val, ha⟩
        rw [hc]
        simp only [insertRoots, ha, ↓reduceDIte]
      · simp only [insertRoots, ha, ↓reduceDIte]
        have h0 : (f.coords (Lie.targetMapLinear j F X.val)).2 a = 0 := by
          rw [hc]
          simp only [insertRoots, ha, ↓reduceDIte]
        exact (congrArg (P.graded.reduce (rootDepth v d a))
          (Subtype.ext h0 : (⟨_, _⟩ : P.graded.piece (rootDepth v d a)) = 0)).trans (map_zero _)

end Langlands.Endoscopy.Weighted.Facet
