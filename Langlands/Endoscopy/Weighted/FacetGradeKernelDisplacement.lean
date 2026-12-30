import Langlands.Endoscopy.Weighted.FacetGradeKernelLieInputs
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # Detecting grade kernels by displacements -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000

namespace Displacement

/-- A map of coset spaces specified on representatives. -/
private theorem relIndex_eq_of_map {G L : Type*} [Group G] [AddCommGroup L]
    (H A : Subgroup G) (T S : AddSubgroup L) (φ : A → S)
    (hφ : ∀ a b : A, a.val⁻¹ * b.val ∈ H ↔ -(φ a).val + (φ b).val ∈ T)
    (hs : ∀ y : S, ∃ a : A, -(φ a).val + y.val ∈ T) :
    H.relIndex A = T.relIndex S := by
  have key : ∀ a b : A, QuotientGroup.leftRel (H.subgroupOf A) a b ↔
      QuotientAddGroup.leftRel (T.addSubgroupOf S) (φ a) (φ b) := by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    exact hφ a b
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' φ fun a b => (key a b).mp) ⟨?_, ?_⟩)
  · simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun a => ?_
    refine Quotient.ind' fun b => ?_
    exact (key a b).mpr
  · refine Quotient.ind' fun y => ?_
    obtain ⟨a, ha⟩ := hs y
    refine ⟨Quotient.mk'' a, ?_⟩
    rw [Quotient.map'_mk'', Quotient.eq'', QuotientAddGroup.leftRel_apply]
    exact ha

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v v' : ToralPoint D ℚ}

variable (f : C.Coordinates)

theorem strict_of_lt {s d : ℚ} (hs : s < d) : f.lattice v d ≤ f.strict v s := by
  simpa using (f.lattice_add_le_strict (v := v) (d := s) (sub_pos.mpr hs))

/-- If the depth bound `d` fails, the vector has some exact depth below `d`. -/
theorem exists_exact {d : ℚ} {X : RationalLie.Space C.G} (hX : X ∉ f.lattice v d) :
    ∃ s : ℚ, s < d ∧ X ∈ f.lattice v s ∧ X ∉ f.strict v s := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  let J := Option (S ⊕ R)
  let c : J → ℚ := fun j => j.elim 0 (Sum.elim (fun _ => 0)
    (fun a => v (D.datum.root a)))
  let z : J → WithTop ℚ := fun j => j.elim (d : WithTop ℚ)
    (Sum.elim (fun χ => P.graded.val ((f.coords X).1 χ.val))
      (fun a => P.graded.val ((f.coords X).2 a)))
  have aux (j : J) : ∃ q : ℚ, ((q - c j : ℚ) : WithTop ℚ) ≤ z j ∧
      (q < d → z j = ((q - c j : ℚ) : WithTop ℚ)) := by
    by_cases hz : z j = ⊤
    · exact ⟨d, hz ▸ le_top, fun h => (lt_irrefl d h).elim⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hz
    exact ⟨s + c j, by rw [add_sub_cancel_right, hs], fun _ => by rw [add_sub_cancel_right, hs]⟩
  choose q hq he using aux
  obtain ⟨j, -, hmin⟩ := Set.exists_min_image Set.univ q (Set.toFinite _)
    ⟨none, Set.mem_univ _⟩
  have lower {s : ℚ} (hs : s ≤ q j) : X ∈ f.lattice v s := by
    have hle (l : J) : ((s - c l : ℚ) : WithTop ℚ) ≤ z l :=
      le_trans (WithTop.coe_le_coe.mpr (sub_le_sub (hs.trans (hmin l trivial)) le_rfl)) (hq l)
    refine (f.mem_lattice v s X).mpr ⟨fun χ => ?_, fun a => hle (some (.inr a))⟩
    have hmem : ∀ ψ ∈ Submodule.span ℤ (S : Set D.X), (f.coords X).1 ψ ∈ P.graded.piece s := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem ψ hψ =>
        apply (P.graded.mem_piece _ _).mpr
        simpa [z, c] using hle (some (.inl ⟨ψ, hψ⟩))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n
    exact (P.graded.mem_piece _ _).mp (hmem χ (hS ▸ Submodule.mem_top))
  have hj : q j < d := lt_of_not_ge (fun h => hX (lower h))
  refine ⟨q j, hj, lower le_rfl, fun h => ?_⟩
  have hlt : ((q j - c j : ℚ) : WithTop ℚ) < z j := by
    rcases j with _ | (χ | a)
    · simpa [z, c] using hj
    · simpa [z, c] using h.1 χ.val
    · exact h.2 a
  exact hlt.ne (he j hj).symm

variable {f}

theorem mem_iff (hr : ∀ d, (f.leading v d).range = t.grade v d)
    (g : rationalPoints C.G) :
    g ∈ f.gradeKernel hr ↔ g ∈ C.fixer v ∧ ∀ (d : ℚ) (X : RationalLie.Space C.G),
      X ∈ f.lattice v d → g • X - X ∈ f.strict v d := by
  change g ∈ ((f.gradePerm hr).ker.map (C.fixer v).subtype : Set (rationalPoints C.G)) ↔ _
  rw [f.gradePerm_ker_eq hr, Set.mem_ofPred_eq, C.mem_fixer]
  refine and_congr_right fun hg => ⟨fun h d X hX => ?_, fun h d X Y hY => ?_⟩
  · let U : f.lattice v d := ⟨X, hX⟩
    let V : f.lattice v d := ⟨g • X, f.smul_mem_lattice ((C.mem_fixer _ _).mpr hg) hX⟩
    exact (f.leading_zero_iff v d (V - U)).mp (by rw [map_sub, h d U V rfl, sub_self])
  · rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff]
    change Y.val - X.val ∈ f.strict v d
    rw [hY]
    exact h d X.val X.property

theorem mem_of_increase {w : Words W} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hr : C.Realizes t) (hv : t.Position v)
    {g : rationalPoints C.G} (hh : valuationHeight C.G g = 0)
    (h : ∀ (d : ℚ) (X : RationalLie.Space C.G), X ∈ f.lattice v d →
      g • X - X ∈ f.strict v d) :
    g ∈ f.gradeKernel (fun d => hr.leading_range d hv f) := by
  refine (mem_iff _ _).mpr ⟨(C.mem_fixer _ _).mpr ?_, h⟩
  refine (FixesRational.fixesRational hp hn hC hr hv g).mpr ⟨hh, fun d X => ?_⟩
  rw [f.splitBound_iff, f.splitBound_iff]
  constructor
  · intro hY
    by_contra hX
    obtain ⟨s, hs, hXs, hnX⟩ := exists_exact f hX
    exact hnX (by simpa only [sub_sub_cancel] using
      (f.strict v s).sub_mem (strict_of_lt f hs hY) (h s X hXs))
  · intro hX
    simpa only [sub_add_cancel] using (f.lattice v d).add_mem (f.strict_le v d (h d X hX)) hX

/-- Compare the two indices using one toral vector and the action of the
second kernel on the strict lattice at the first position. -/
theorem relIndex_eq (hr : C.Realizes t) (hv : t.Position v) (hv' : t.Position v')
    (hfix : f.gradeKernel (fun d => hr.leading_range d hv' f) ≤ C.fixer v)
    {Z : RationalLie.Space C.G} (hZ : Z ∈ f.lattice v' 0)
    (hdet : ∀ g ∈ f.gradeKernel (fun d => hr.leading_range d hv' f),
      g ∈ f.gradeKernel (fun d => hr.leading_range d hv f) ↔ g • Z - Z ∈ f.strict v 0)
    (honto : ∀ Y ∈ f.strict v' 0, ∃ g ∈ f.gradeKernel (fun d => hr.leading_range d hv' f),
      Y - (g • Z - Z) ∈ f.strict v 0) :
    (f.gradeKernel (fun d => hr.leading_range d hv f)).relIndex
      (f.gradeKernel (fun d => hr.leading_range d hv' f)) =
      (f.strict v 0).relIndex (f.strict v' 0) := by
  let K := f.gradeKernel (fun d => hr.leading_range d hv' f)
  let φ : K → f.strict v' 0 := fun g =>
    ⟨g.val • Z - Z, ((mem_iff _ _).mp g.property).2 _ _ hZ⟩
  refine relIndex_eq_of_map _ _ _ _ φ (fun a b => ?_) (fun Y => ?_)
  · rw [hdet _ (K.mul_mem (K.inv_mem a.property) b.property)]
    have he : a.val • ((a.val⁻¹ * b.val) • Z - Z) = -(φ a).val + (φ b).val := by
      have hsub (g : rationalPoints C.G) (X Y : RationalLie.Space C.G) :
          g • (X - Y) = g • X - g • Y :=
        map_sub (GroupScheme.adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) X Y
      rw [hsub, mul_smul, smul_inv_smul]
      dsimp only [φ]
      abel
    rw [← he]
    refine ⟨fun h => f.smul_mem_strict (hfix a.property) h, fun h => ?_⟩
    simpa only [inv_smul_smul] using f.smul_mem_strict ((C.fixer v).inv_mem (hfix a.property)) h
  · obtain ⟨g, hg, he⟩ := honto Y.val Y.property
    exact ⟨⟨g, hg⟩, by rw [add_comm, ← sub_eq_add_neg]; exact he⟩

end Displacement

end Langlands.Endoscopy.Weighted.Facet
