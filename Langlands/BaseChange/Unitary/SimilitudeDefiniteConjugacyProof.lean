import Langlands.BaseChange.Unitary.SimilitudeDefiniteConjugacy
import Langlands.Shimura.Unitary.DefiniteUnitarySpectralConjugacy
import Langlands.GroupScheme.AffinePointPiProducts

/-! # From algebra conjugacy to definite similitude conjugacy -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev adj (n : ℕ) : AlgebraInvolution ℝ (Mat n) := AlgebraInvolution.ofStar

private theorem multiplier_pos {n : ℕ} (hn : 0 < n) (g : (adj n).similitudes) :
    0 < ((adj n).multiplier g : ℝ) := by
  let i : Fin n := ⟨0, hn⟩
  let a : Mat n := g.val.1
  let r : ℝˣ := (adj n).multiplier g
  have h : a * star a = algebraMap ℝ (Mat n) (r : ℝ) :=
    ((adj n).mem_similitudes_iff g.val).mp g.property
  have hrow : (∑ j, a i j * star (a i j)) = (r : ℂ) := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.algebraMap_matrix_apply] using
      congrArg (fun m : Mat n => m i i) h
  have hre : (∑ j, Complex.normSq (a i j)) = (r : ℝ) := by
    simpa only [map_sum, Complex.reAddGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re] using congrArg Complex.reAddGroupHom hrow
  have hnonneg : 0 ≤ (r : ℝ) :=
    hre ▸ Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (a i j)
  exact lt_of_le_of_ne hnonneg (Units.ne_zero r).symm

private theorem matrix_conjugacy {n : ℕ} (hn : 0 < n)
    (x y : (signatureAdjoint n n).similitudes)
    (hm : (signatureAdjoint n n).multiplier x = (signatureAdjoint n n).multiplier y)
    (hu : IsConj x.val.1 y.val.1) : IsConj x y := by
  have hp : ∀ g : (signatureAdjoint n n).similitudes,
      0 < ((signatureAdjoint n n).multiplier g : ℝ) := by
    rw [signatureAdjoint_definite]
    exact multiplier_pos hn
  let σ := signatureAdjoint n n
  obtain ⟨⟨a, u⟩, rfl⟩ := σ.positiveScalarUnitaryProduct_surjective hp x
  obtain ⟨⟨b, v⟩, rfl⟩ := σ.positiveScalarUnitaryProduct_surjective hp y
  have hab : a = b := by
    have h := congrArg (fun r : ℝˣ => (r : ℝ)) hm
    change (a.val : ℝ) ^ 2 * 1 = (b.val : ℝ) ^ 2 * 1 at h
    rw [mul_one, mul_one] at h
    exact Subtype.ext (Units.ext ((pow_left_inj₀ a.property.le b.property.le
      (by decide : 2 ≠ 0)).mp h))
  subst b
  obtain ⟨w, hw⟩ := isConj_iff.mp hu
  change w * (AlgebraInvolution.scalarUnits a.val * u.val) * w⁻¹ =
    AlgebraInvolution.scalarUnits a.val * v.val at hw
  rw [← mul_assoc, (AlgebraInvolution.scalarUnits_commute a.val w).symm.eq,
    mul_assoc, mul_assoc] at hw
  have he : w * u.val * w⁻¹ = v.val := (mul_assoc _ _ _).trans (mul_left_cancel hw)
  have hv : IsConj u v := by
    apply isConj_definiteUnitary_of_charpoly_eq
    rw [← he, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm,
      ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨z, hz⟩ := isConj_iff.mp (σ.unitaryInclusion.map_isConj hv)
  refine isConj_iff.mpr ⟨z, ?_⟩
  rw [AlgebraInvolution.positiveScalarUnitaryProduct_apply,
    AlgebraInvolution.positiveScalarUnitaryProduct_apply, ← mul_assoc,
    (σ.scalarSimilitude_commute a.val z).symm.eq, mul_assoc, mul_assoc, ← mul_assoc z, hz]

end Matrix

private theorem reflect_conjugacy {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {x y : X} (h : IsConj (e x) (e y)) : IsConj x y := by
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    e.symm.toMonoidHom.map_isConj h

section Coefficients

variable {k B : Type} [Field k] [Ring B] [Algebra k B] [Algebra k ℝ]
  (s : AlgebraInvolution k B) {n : ℕ} (hn : 0 < n)
  (e : ℝ ⊗[k] B ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (he : ∀ x, e (s.baseChange ℝ x) = signatureAdjoint n n (e x))

include hn he in
private theorem projected_conjugacy {R : Type} [CommRing R] [Algebra k R]
    (x y : s.Points R) (hm : (s.baseChange R).multiplier x = (s.baseChange R).multiplier y)
    (hu : IsConj ((s.baseChange R).underlyingUnit x) ((s.baseChange R).underlyingUnit y))
    (p : R →ₐ[k] ℝ) : IsConj (s.pointsMap p x) (s.pointsMap p y) := by
  apply reflect_conjugacy ((s.baseChange ℝ).similitudesEquiv (signatureAdjoint n n) e he)
  apply matrix_conjugacy hn
  · exact congrArg (Units.map p.toMonoidHom) hm
  · exact (Units.map e.toMonoidHom).map_isConj
      ((Units.map (AlgebraInvolution.changeCoefficients (A := B) p).toMonoidHom).map_isConj hu)

omit [Algebra k ℝ] in
private theorem split_conjugacy {R S I : Type} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] {d : ℕ} (b : Module.Basis (Fin d) k B) (a : R ≃ₐ[k] (I → S))
    (x y : s.Points R)
    (h : ∀ p : R →ₐ[k] S, IsConj (s.pointsMap p x) (s.pointsMap p y)) : IsConj x y := by
  let G := globalSimilitudeGroup b s
  let A := fun _ : I => CommAlgCat.of k S
  let E := affinePointsEquiv b s (CommAlgCat.of k R)
  let F := affinePointsEquiv b s (CommAlgCat.of k S)
  let P := (G.affinePointFunctor.mapIso (CommAlgCat.isoMk a)).groupIsoToMulEquiv
  let Q := E.symm.trans (P.trans (G.affinePointsPiEquiv A))
  let p := fun i => (Pi.evalAlgHom k (fun _ : I => S) i).comp a.toAlgHom
  have hQ (z : s.Points R) (i : I) : F (Q z i) = s.pointsMap (p i) z := by
    change F (G.affinePointMap (CommAlgCat.ofHom (Pi.evalAlgHom k (fun _ : I => S) i))
      (G.affinePointMap (CommAlgCat.ofHom a.toAlgHom) (E.symm z))) = _
    rw [← MonoidHom.comp_apply, ← GroupScheme.affinePointMap_comp]
    have heq := affinePointsEquiv_naturality b s (CommAlgCat.ofHom (p i)) (E.symm z)
    change F _ = s.pointsMap (p i) (E (E.symm z)) at heq
    exact heq.trans (congrArg (s.pointsMap (p i)) (E.apply_symm_apply z))
  have hxy (i : I) : IsConj (Q x i) (Q y i) := by
    apply reflect_conjugacy F
    rw [hQ, hQ]
    exact h (p i)
  choose c hc using fun i => isConj_iff.mp (hxy i)
  exact reflect_conjugacy Q (isConj_iff.mpr ⟨c, funext hc⟩)

end Coefficients

/-- Conjugators can be chosen in the similitude group on every definite factor. -/
theorem similitudeDefiniteConjugacy : SimilitudeDefiniteConjugacy := by
  intro k B _ _ _ _ _ s n hn e he R _ _ I a x y hm hu
  exact split_conjugacy s (Module.finBasis k B) a x y (projected_conjugacy s hn e he x y hm hu)

end Langlands.BaseChange.Unitary
