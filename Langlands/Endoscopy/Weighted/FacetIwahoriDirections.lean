import Langlands.Endoscopy.Weighted.FacetIwahoriMotion
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof

/-! # Relative directions and the roots of the minimal Levi -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.Chart.Realizes

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped CategoryTheory.MonObj

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {a : T.toGrp ⟶ C.G} (ht : C.Realizes t) (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

include ht

/-- Every rational direction has a positive multiple given by a split cocharacter. -/
theorem exists_multiple_restrict {l : ToralPoint D ℚ} (hl : t.RationalDirection l) :
    ∃ M : ℕ, 0 < M ∧ ∃ ν : cocharacterLattice T,
      ∀ χ, (latticePairing T (C.restrict ha hs χ) ν : ℚ) = M * l χ := by
  obtain ⟨M, hM, w, hw⟩ := SpecialTame.exists_int_multiple l
  have hi : ∀ τ χ, w (t.weight τ χ) = w χ := by
    intro τ χ
    have h := hw (t.weight τ χ)
    rw [hl τ χ, ← hw χ] at h
    exact_mod_cast h
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment w hi
  obtain ⟨ν, hν⟩ := hψ.exists_cocharacter ha hs
  refine ⟨M, hM, ν, fun χ => ?_⟩
  rw [← hw χ]
  exact congrArg (fun z : ℤ => (z : ℚ)) (LinearMap.congr_fun hν χ)

/-- The Galois action on characters disappears upon restriction to the split torus. -/
theorem restrict_weight (τ : TameOperator k) (χ : D.X) :
    C.restrict ha hs (t.weight τ χ) = C.restrict ha hs χ := by
  apply ha.1.1.isPerfPair_latticePairing.bijective_left.injective
  apply LinearMap.ext
  intro ν
  exact (C.inApartment_restrict ha hs ν).weight_transport ht τ χ

/-- Relative directions detect equality of restrictions to the split torus. -/
theorem restrict_eq_iff (χ χ' : D.X) :
    C.restrict ha hs χ = C.restrict ha hs χ' ↔
      ∀ l, t.RationalDirection l → l χ = l χ' := by
  constructor
  · intro h l hl
    obtain ⟨M, hM, ν, hν⟩ := ht.exists_multiple_restrict ha hs hl
    apply mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity)
    rw [← hν χ, ← hν χ', h]
  · intro h
    apply ha.1.1.isPerfPair_latticePairing.bijective_left.injective
    apply LinearMap.ext
    intro ν
    let l : ToralPoint D ℚ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ
      latticeCopairing T (C.restrict ha hs) ν
    have hl : t.RationalDirection l := by
      intro τ χ₀
      simp only [l, LinearMap.comp_apply, latticeCopairing_apply, ht.restrict_weight ha hs]
    exact Int.cast_injective (α := ℚ) (h l hl)

/-- The minimal roots are exactly the chart roots trivial on the maximal split torus. -/
theorem mem_minimalRoots_iff (b : D.I) :
    b ∈ t.minimalRoots ↔ b ∈ R ∧ C.restrict ha hs (D.datum.root b) = 0 := by
  have h := ht.restrict_eq_iff ha hs (D.datum.root b) 0
  simp only [map_zero] at h
  exact and_congr_right fun _ => h.symm

end Langlands.Endoscopy.Weighted.Facet.Chart.Realizes
