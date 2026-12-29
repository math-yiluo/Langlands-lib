import Langlands.Endoscopy.Weighted.FacetBoundVolume
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetRootSlopes
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Endoscopy.Weighted.TameStage

/-! # Depth and volume in geometric Lie coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
local notation "J" => Fin (Module.finrank ℤ D.X) ⊕ R
attribute [local instance] rootsFinite

open FixerTopology

private def offsets (q : R → ℚ) : J → ℚ := Sum.elim (fun _ => 0) q

private theorem rootBound_coords (C : Chart R P) (q : R → ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    rootBound C q d X ↔ ∀ j : J, (((d - offsets q j : ℚ) : ℝ) : WithTop ℝ) ≤ ν (coords C X j) := by
  constructor
  · rintro ⟨ht, hr⟩ (i | a)
    · rw [offsets, Sum.elim_inl, sub_zero]
      exact ht (Module.finBasis ℤ D.X i)
    · exact hr a
  · intro h
    refine ⟨le_ord_of_basis (Module.finBasis ℤ D.X) _ _ (fun i => ?_), fun a => h (.inr a)⟩
    have hi := h (.inl i)
    rw [offsets, Sum.elim_inl, sub_zero] at hi
    exact hi

private theorem sub_le_iff (x y : ℚ) (z : WithTop ℝ) :
    (((x - y : ℚ) : ℝ) : WithTop ℝ) ≤ z ↔ ((x : ℝ) : WithTop ℝ) ≤ z + ((y : ℝ) : WithTop ℝ) := by
  induction z using WithTop.recTopCoe with
  | top => simp
  | coe z => rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, Rat.cast_sub,
      sub_le_iff_le_add]

/-- A nonzero vector fixed over the tame field has an attained rational depth.
Every scalar multiple is tested by comparing its value with the depth shift. -/
theorem exists_depth {t : Transport R k} (ht : C.Realizes t) (v : ToralPoint D ℚ)
    {X : Additive (lieKernel C.G K)} (hne : X ≠ 0)
    (hfix : ∀ σ ∈ B.tameField.fixingSubgroup, σ • X = X) :
    ∃ q : ℚ, ∀ (d : ℚ) (z : K), C.splitBound v d (z • X) ↔
      (((d - q : ℚ) : ℝ) : WithTop ℝ) ≤ ν z := by
  classical
  let w : R → ℚ := fun a => v (D.datum.root a)
  let κ (j : J) := ν (coords C X j) + ((offsets w j : ℝ) : WithTop ℝ)
  have he (d : ℚ) (Y : Additive (lieKernel C.G K)) :
      C.splitBound v d Y ↔ ∀ j : J,
        (((d - offsets w j : ℚ) : ℝ) : WithTop ℝ) ≤ ν (coords C Y j) :=
    (splitBound_iff_rootBound (z := v) (q := w) (fun _ => rfl) d Y).trans (rootBound_coords C w d Y)
  obtain ⟨h1, h2⟩ := PositionDescent.coords_mem_of_fixed ht hfix
  have hmem : ∀ j : J, coords C X j ∈ B.tameField := by
    rintro (i | a)
    · exact h1 _
    · exact h2 a
  have hj : ∃ j : J, coords C X j ≠ 0 := by
    by_contra! h
    exact hne (coords_injective C (by rw [map_zero]; exact funext h))
  obtain ⟨j, hj⟩ := hj
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ κ ⟨j, Finset.mem_univ _⟩
  have hm0 : coords C X m ≠ 0 := by
    intro hm0
    obtain ⟨r, hr, -⟩ := B.exists_rat_addValuation (hmem j) hj
    have hle := hm j (Finset.mem_univ _)
    unfold κ at hle
    rw [hm0, AddValuation.map_zero, WithTop.top_add, hr, ← WithTop.coe_add] at hle
    exact WithTop.coe_ne_top (top_unique hle)
  obtain ⟨r, hr, -⟩ := B.exists_rat_addValuation (hmem m) hm0
  let q := r + offsets w m
  have hq : ((q : ℝ) : WithTop ℝ) = κ m := by
    rw [show q = r + offsets w m from rfl, Rat.cast_add, WithTop.coe_add]
    exact congrArg (· + ((offsets w m : ℝ) : WithTop ℝ)) hr.symm
  have hb : C.splitBound v q X := by
    apply (he q X).mpr
    intro i
    rw [sub_le_iff, hq]
    exact hm i (Finset.mem_univ _)
  refine ⟨q, fun d z => ⟨fun h => ?_, fun h => FixesRational.splitBound_smul C v z h hb⟩⟩
  have hle := (he d _).mp h m
  rw [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul, sub_le_iff, add_assoc] at hle
  rwa [sub_le_iff, hq]

private theorem coords_surjective (C : Chart R P) : Function.Surjective (coords C) := by
  intro z
  let b := Module.finBasis ℤ D.X
  let T : ToralPoint D K := b.constr ℤ (fun i => z (.inl i))
  refine ⟨C.expand (T, fun a => z (.inr a)), ?_⟩
  funext j
  cases j with
  | inl i =>
    change (C.expand.symm (C.expand (T, fun a => z (.inr a)))).1 (b i) = z (.inl i)
    rw [LinearEquiv.symm_apply_apply]
    exact Module.Basis.constr_basis b ℤ _ _
  | inr a =>
    change (C.expand.symm (C.expand (T, fun a => z (.inr a)))).2 a = z (.inr a)
    rw [LinearEquiv.symm_apply_apply]

private theorem sum_root_zero (C : Chart R P) (v : ToralPoint D ℚ) :
    ∑ a : R, v (D.datum.root a) = 0 := by
  classical
  let p := C.p.toSplitPinning
  let := p.rootDatum.indexNeg
  let := Fintype.ofFinite p.rootIndex
  let f (j : p.rootIndex) := v (D.datum.root (C.L.index j))
  have hn (j : p.rootIndex) : f (-j) = -f j := by
    have he : D.datum.root (C.L.index (-j)) = -D.datum.root (C.L.index j) := by
      apply C.L.weight.injective
      rw [C.L.root, map_neg, C.L.root]
      change p.rootDatum.root (-j) = -p.rootDatum.root j
      simp
    simp only [f, he, map_neg]
  have e : ∑ j, f (-j) = ∑ j, f j := Equiv.sum_comp (Equiv.neg _) f
  simp only [hn, Finset.sum_neg_distrib] at e
  rw [← Equiv.sum_comp C.L.index (fun a => v (D.datum.root a))]
  change ∑ j, f j = 0
  linarith

/-- The image of the original weighted bounds under an adjoint map cannot
fit into a system of offsets of negative total weight. -/
theorem nonneg_sum (C : Chart R P) (g : GeometricLie.Points K C.G)
    (v : ToralPoint D ℚ) (q : R → ℚ)
    (h : ∀ d X, C.splitBound v d X → rootBound C q d (adjoint C.G K g X)) :
    0 ≤ ∑ a, q a := by
  classical
  let w : R → ℚ := fun a => v (D.datum.root a)
  let e := LinearEquiv.ofBijective (coords C) ⟨coords_injective C, coords_surjective C⟩
  let b := Module.Basis.ofEquivFun e
  have hb (X : Additive (lieKernel C.G K)) (j : J) : b.repr X j = coords C X j :=
    Module.Basis.ofEquivFun_repr_apply e X j
  have hcol (i : J) : C.splitBound v (offsets w i) (b i) := by
    rw [splitBound_iff_rootBound (z := v) (q := w) (fun _ => rfl), rootBound_coords]
    intro j
    rw [← hb, Module.Basis.repr_self_apply]
    split_ifs with hij
    · subst j
      simp
    · simp
  have hdet : LinearMap.det (adjoint C.G K g) = 1 :=
    Aubert.General.RationalPointFamily.det_adjoint_eq_one_of_adjointDeterminantCharacter_eq_zero
      C.G (Lie.connectedReductiveAdjointDeterminant F C.G C.redG) (CommAlgCat.of F K) g
  have hd := det_bound ν b (adjoint C.G K g) (offsets w) (offsets q)
    (fun i j => by rw [hb]; exact (rootBound_coords C q _ _).mp (h _ _ (hcol i)) j)
  have hs : ∑ i : J, (offsets w i - offsets q i) = -∑ a, q a := by
    rw [Fintype.sum_sum_type]
    simp only [offsets, Sum.elim_inl, Sum.elim_inr, sub_self, Finset.sum_const_zero,
      zero_add, Finset.sum_sub_distrib, w, sum_root_zero C v, zero_sub]
  rw [hs, hdet, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe, Rat.cast_nonpos,
    neg_nonpos] at hd
  exact hd

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
