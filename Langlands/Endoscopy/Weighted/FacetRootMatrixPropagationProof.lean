import Langlands.Endoscopy.Weighted.FacetRootMatrixPropagation
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof

/-! # Propagation by opposite brackets and root sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable IsLocalRing
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i ux uy r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "K" => SeparableClosure F
local notation "Ω" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F
local notation "ι" => algebraMap O K

namespace CommonMatrix

variable {n : ℕ} {x y : Matrix (Fin n) (Fin n) (SeparableClosure F)}
    {z w : Matrix (Fin n) (Fin n) (AlgebraicClosure k)}

private theorem comm (h : CommonMatrix B x z) (g : CommonMatrix B y w) :
    CommonMatrix B (x * y - y * x) (z * w - w * z) := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨l, rfl, rfl⟩ := g
  refine ⟨m * l - l * m, ?_, ?_⟩ <;>
    simp only [← RingHom.mapMatrix_apply, map_sub, map_mul]

private theorem scale (h : CommonMatrix B x z) (t : O) :
    CommonMatrix B (ι t • x) (B.integerResidue t • z) := by
  obtain ⟨m, rfl, rfl⟩ := h
  refine ⟨t • m, ?_, ?_⟩ <;> ext a b <;>
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem times_int (h : CommonMatrix B x z) (q : ℤ) :
    CommonMatrix B (q • x) (q • z) := by
  simpa only [map_intCast, Int.cast_smul_eq_zsmul] using h.scale (q : O)

private theorem unit_of_residue {t : O} (h : B.integerResidue t ≠ 0) : IsUnit t := by
  apply (residue_ne_zero_iff_isUnit t).mp
  intro ht
  apply h
  change B.extensionIntegersResidue (residue O t) = 0
  rw [ht, map_zero]

private theorem cancel_int {q : ℤ} (hq : (q : Ω) ≠ 0)
    (h : CommonMatrix B (q • x) (q • z)) : CommonMatrix B x z := by
  obtain ⟨v, hv⟩ := unit_of_residue (B := B) (t := (q : O)) (by rwa [map_intCast])
  have he : (↑v⁻¹ : O) * (q : O) = 1 := by rw [← hv, Units.inv_mul]
  have hh := h.scale (v⁻¹ : Oˣ)
  rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul Ω, smul_smul, smul_smul,
    ← map_intCast ι, ← map_intCast B.integerResidue, ← map_mul, ← map_mul, he,
    map_one, map_one, one_smul, one_smul] at hh
  exact hh

/-- Recover a common scalar by reading one entry which survives reduction. -/
private theorem recover {c : K} {d : Ω} (h : CommonMatrix B x z)
    (g : CommonMatrix B (c • x) (d • z)) (hne : d • z ≠ 0) :
    ∃ t : O, ι t = c ∧ B.integerResidue t = d := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨l, hl, hl'⟩ := g
  obtain ⟨a, b, hab⟩ : ∃ a b, B.integerResidue (m a b) ≠ 0 := by
    by_contra! he
    apply hne
    rw [show m.map B.integerResidue = 0 from Matrix.ext he, smul_zero]
  obtain ⟨v, hv⟩ := unit_of_residue (B := B) hab
  have hc : ι (l a b) = c * ι (m a b) := congrFun (congrFun hl a) b
  have hd : B.integerResidue (l a b) = d * B.integerResidue (m a b) :=
    congrFun (congrFun hl' a) b
  refine ⟨l a b * ↑v⁻¹, ?_, ?_⟩
  · rw [map_mul, hc, mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, mul_one]
  · rw [map_mul, hd, mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, mul_one]

end CommonMatrix

variable {D : BasedDatum.{i,ux,uy}} {W R : Set D.I} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} {w : Words W} {N : ℕ}

attribute [local instance] splitAffineBaseChange affineBaseChange rootsFinite

private theorem bracket_ne_zero (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (hS : S.NormalizedBy w)
    {a b d : R} (hd : D.datum.root d = D.datum.root a + D.datum.root b) :
    ⁅S.root a, S.root b⁆ ≠ 0 := by
  intro he
  apply S.raw_lie_ne_zero (five_le_of_good hp hr hd) _ hd
  · apply S.lie_raw_of_root
    rwa [map_zero]
  · intro a' b' hb
    obtain ⟨q, -, hq, -, ht⟩ := exists_bracket_normalized_opposite hp hr hC hS hb
    refine ⟨q, hq, S.lie_raw_of_root ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    exact ht

private theorem propagate (C : Chart R P) (Q : R → Prop)
    (hs : ∀ j : C.p.base.support, Q (C.L.index j.val))
    (hn : ∀ (j : C.p.base.support) (b : R), D.datum.root b = -D.datum.root (C.L.index j.val) → Q b)
    (ha : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b → Q a → Q b → Q d) :
    ∀ a : R, Q a := by
  let p := C.p.toSplitPinning
  let := p.rootDatum.indexNeg
  have neg (j : p.rootIndex) : D.datum.root (C.L.index (-j)) = -D.datum.root (C.L.index j) := by
    apply C.L.weight.injective
    rw [map_neg, C.L.root, C.L.root]
    simp [p]
  have add (i j l : p.rootIndex) (h : p.rootDatum.root l = p.rootDatum.root i + p.rootDatum.root j) :
      D.datum.root (C.L.index l) = D.datum.root (C.L.index i) + D.datum.root (C.L.index j) := by
    apply C.L.weight.injective
    rw [map_add, C.L.root, C.L.root, C.L.root]
    exact h
  let both (i : p.rootIndex) := Q (C.L.index i) ∧ Q (C.L.index (-i))
  have simple (j : p.rootIndex) (hj : j ∈ p.base.support) : both j :=
    ⟨hs ⟨j, hj⟩, hn ⟨j, hj⟩ _ (neg j)⟩
  intro a
  obtain ⟨i, rfl⟩ := C.L.index.surjective a
  suffices both i from this.1
  apply p.base.induction_add i (p := both) _ simple
  · intro i j l h hi hj
    have hij := add i j l h
    exact ⟨ha _ _ _ hij hi.1 (simple j hj).1,
      ha _ _ _ (by rw [neg l, neg i, neg j, hij, neg_add]) hi.2 (simple j hj).2⟩
  · intro j hj
    change both (-j)
    unfold both
    rw [neg_neg]
    exact hj.symm

/-- Opposite and additive bracket relations determine the common root matrices. -/
theorem rootMatrixPropagation : RootMatrixPropagationStatement.{i,ux,uy,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C S w N hp hr hC hS n X Z hz hx hZ ht hs hn
  apply propagate C (fun a => CommonMatrix B (X (C.root a)) (Z (S.root a))) hs
  · intro j b hb
    let a := C.L.index j.val
    obtain ⟨m, c, d, hc, hd⟩ := hn j b hb
    obtain ⟨q, -, hq, h1, h2⟩ := exists_bracket_normalized_opposite hp hr hC hS hb
    have hm : CommonMatrix B (m.map (algebraMap (sepClosureIntegers F) (SeparableClosure F)))
        (m.map B.integerResidue) := ⟨m, rfl, rfl⟩
    have hh := CommonMatrix.comm (hs j) hm
    have eq1 := congrArg X h1
    have eq2 := congrArg Z h2
    rw [hx, hc, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_zsmul] at eq1
    rw [hZ, hd, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_zsmul] at eq2
    have hne : Z (S.expand (toralCoroot (AlgebraicClosure k) a, 0)) ≠ 0 := by
      intro h0
      apply S.corootVector_ne_zero (two_ne_zero_bar hp hr a) a
      unfold SplitChart.corootVector
      have e := hz (h0.trans (map_zero Z).symm)
      change (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G _).symm
        (S.expand (toralCoroot (AlgebraicClosure k) a, 0)) = 0
      rw [e, map_zero]
    obtain ⟨t, tc, td⟩ := hh.recover (c := c) (d := d)
      (by rw [eq1, eq2]; exact CommonMatrix.times_int (ht a) q)
      (by rw [eq2, ← Int.cast_smul_eq_zsmul (AlgebraicClosure k)]; exact smul_ne_zero hq hne)
    rw [hc, hd, ← tc, ← td]
    exact hm.scale t
  · intro a b d h ha hb
    obtain ⟨q, h1, h2⟩ := exists_bracket_normalized hp hr hC hS h
    have hq : (q : AlgebraicClosure k) ≠ 0 := by
      intro h0
      apply bracket_ne_zero hp hr hC hS h
      rw [h2, ← Int.cast_smul_eq_zsmul (AlgebraicClosure k), h0, zero_smul]
    have hh := CommonMatrix.comm ha hb
    rw [← hx, ← hZ, h1, h2, map_zsmul, map_zsmul] at hh
    exact CommonMatrix.cancel_int hq hh

end Langlands.Endoscopy.Weighted.Facet
