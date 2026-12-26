import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Extending sections from a closed subscheme in smooth coordinates -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.FrameCoordinates
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {R A : CommRingCat.{u}} {T D : Scheme.{u}}

private abbrev coord {R : CommRingCat.{u}} (j : T ⟶ Spec R) : R ⟶ Γ(T, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ j.appTop

private theorem recover (j : T ⟶ Spec R) : T.toSpecΓ ≫ Spec.map (coord j) = j := by
  rw [coord, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private abbrev base (R : CommRingCat.{u}) (n : ℕ) : R ⟶ CommRingCat.of (MvPolynomial (Fin n) R) :=
  CommRingCat.ofHom MvPolynomial.C

private theorem extend_ring {B C : CommRingCat.{u}} {n : ℕ}
    (q : B ⟶ C) (hq : Function.Surjective q.hom) (f : R ⟶ B)
    (g : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ C) (he : base R n ≫ g = f ≫ q) :
    ∃ e : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ B, base R n ≫ e = f ∧ e ≫ q = g := by
  choose x hx using fun i : Fin n => hq (g.hom (MvPolynomial.X i))
  refine ⟨CommRingCat.ofHom (MvPolynomial.eval₂Hom f.hom x), ?_, ?_⟩
  · exact CommRingCat.hom_ext (MvPolynomial.eval₂Hom_comp_C f.hom x)
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change q.hom (MvPolynomial.eval₂Hom f.hom x (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) r
    · intro i
      change q.hom (MvPolynomial.eval₂Hom f.hom x (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      exact hx i

private theorem extend_poly [IsAffine T] {n : ℕ} (d : D ⟶ T) [IsClosedImmersion d]
    (j : T ⟶ Spec R) (a : D ⟶ Spec (.of (MvPolynomial (Fin n) R)))
    (he : a ≫ Spec.map (base R n) = d ≫ j) :
    ∃ s : T ⟶ Spec (.of (MvPolynomial (Fin n) R)), s ≫ Spec.map (base R n) = j ∧ d ≫ s = a := by
  have hc : base R n ≫ coord a = coord j ≫ d.appTop := by
    unfold coord
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc,
      ← Scheme.Hom.comp_appTop, he, Scheme.Hom.comp_appTop]
  obtain ⟨e, hb, hq⟩ := extend_ring d.appTop (IsClosedImmersion.isAffine_surjective_of_isAffine d).2
    (coord j) (coord a) hc
  refine ⟨T.toSpecΓ ≫ Spec.map e, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_comp, hb, recover]
  · rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp, hq, recover]

/-- A map into a standard smooth affine chart from a closed subscheme of
an affine test extends to an étale neighbourhood, with a specified lift of
the closed subscheme. -/
theorem extend_standard [IsAffine T] (d : D ⟶ T) [IsClosedImmersion d]
    (j : T ⟶ Spec R) (a : D ⟶ Spec A) (f : R ⟶ A) (hf : f.hom.IsStandardSmooth)
    (he : a ≫ Spec.map f = d ≫ j) :
    ∃ (P : Scheme.{u}) (b : P ⟶ T) (p : P ⟶ Spec A) (l : D ⟶ P),
      Etale b ∧ p ≫ Spec.map f = b ≫ j ∧ l ≫ b = d ∧ l ≫ p = a := by
  obtain ⟨n, g, hg, het⟩ := hf.exists_etale_mvPolynomial
  let e : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ A := CommRingCat.ofHom g
  have hbe : base R n ≫ e = f := CommRingCat.hom_ext hg
  have : Etale (Spec.map e) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  obtain ⟨s, hs, ha⟩ := extend_poly d j (a ≫ Spec.map e)
    (by rw [Category.assoc, ← Spec.map_comp, hbe, he])
  refine ⟨pullback s (Spec.map e), pullback.fst _ _, pullback.snd _ _,
    pullback.lift d a ha, inferInstance, ?_, pullback.lift_fst .., pullback.lift_snd ..⟩
  rw [← hbe, Spec.map_comp, ← pullback.condition_assoc, hs]

end Langlands.Ngo.Hitchin.FrameCoordinates
