import Langlands.Ngo.LinearSpringer.BranchGrassmannian
import Langlands.Ngo.LinearSpringer.BranchExtensionProof
import Langlands.Ngo.LinearSpringer.BranchBasisProof
import Langlands.GroupScheme.Loop.CosetComparisonProof

/-! # Descent of the normalized loop and Grassmannian classes -/

noncomputable section
universe u

open CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.FiniteFreeAlgebraUnits
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Ngo.LinearSpringer
namespace BranchGrassmannian

variable {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Algebra R A]
  {n : ℕ} (b : Module.Basis (Fin n) R A)

private def points (S : Type u) [CommRing S] [Algebra R S] :
    Lie.AffinePoints (groupScheme b) S ≃* (A ⊗[R] S)ˣ :=
  (algebraPointsEquiv b S).trans
    (Units.mapEquiv (Algebra.TensorProduct.comm R S A).toMulEquiv)

private lemma points_map {S T : Type u} [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] (f : S →ₐ[R] T) (x : Lie.AffinePoints (groupScheme b) S) :
    (points b T (Lie.affineMap (groupScheme b) f x)).val =
      Algebra.TensorProduct.map (AlgHom.id R A) f (points b S x).val := by
  unfold points
  rw [MulEquiv.trans_apply, algebraPointsEquiv_affineMap]
  exact DFunLike.congr_fun (Algebra.TensorProduct.comm_comp_map f (AlgHom.id R A))
    (algebraPointsEquiv b S x).val

private lemma decompose {S T W : Type u} [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] [CommRing W] [Algebra R W]
    (f : S →ₐ[R] W) (g : T →ₐ[R] W)
    (h : ∀ x : (A ⊗[R] W)ˣ, ∃ (y : (A ⊗[R] S)ˣ) (z : (A ⊗[R] T)ˣ),
      x.val = Algebra.TensorProduct.map (AlgHom.id R A) f y.val *
        Algebra.TensorProduct.map (AlgHom.id R A) g z.val)
    (x : Lie.AffinePoints (groupScheme b) W) :
    ∃ (y : Lie.AffinePoints (groupScheme b) S) (z : Lie.AffinePoints (groupScheme b) T),
      x = Lie.affineMap (groupScheme b) f y * Lie.affineMap (groupScheme b) g z := by
  obtain ⟨y, z, hx⟩ := h (points b W x)
  refine ⟨(points b S).symm y, (points b T).symm z, (points b W).injective ?_⟩
  rw [map_mul]
  apply Units.ext
  rw [Units.val_mul, points_map, points_map, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, hx]

variable {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

omit [IsAlgClosed k] in
private lemma principal (P : Polynomial (PowerSeries k)) (hp : P.Monic)
    (hd : 0 < P.natDegree) (hs : (genericPolynomial P).Separable) (M : Ideal (normalization P))
    (hM : M.IsMaximal) : ∃ p, M = Ideal.span {p} := by
  obtain ⟨_, _, _, b, _, _, _, _, h⟩ := branchBasis P hp hd hs
  let r : PrimeSpectrum (normalization P) := ⟨M, inferInstance⟩
  let c := ConnectedComponents.mk r
  obtain ⟨m, _, _, hu, hg⟩ := h c
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (b c).toMul
  obtain ⟨p, _, hpm⟩ := (hg x).mp hx
  exact ⟨p, (congrArg PrimeSpectrum.asIdeal (hu r hM rfl)).trans hpm.symm⟩

variable {D : Type u} [CommRing D] [Algebra (PowerSeries k) D]
  [Module.Finite (PowerSeries k) D] [Module.Free (PowerSeries k) D]

set_option maxHeartbeats 800000 in
private lemma cosets (d : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) D)
    (hm : ∀ M : Ideal D, M.IsMaximal → ∃ p, M = Ideal.span {p})
    (f : CommAlgCat.of k k ⟶ CommAlgCat.of k L) :
    Function.Surjective (Loop.mapCosets (k := CommRingCat.of k) (groupScheme d) f) := by
  let K := CommRingCat.of k
  let J := groupScheme d
  let F := Loop.puncturedMap (k := K) f
  let G := ((Loop.restrict K).app (CommAlgCat.of k L)).hom
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, z, h⟩ := decompose d F G ((branchExtension k D hm L).2 F) x
  refine ⟨QuotientGroup.mk y, ?_⟩
  change (QuotientGroup.mk (Lie.affineMap J F y) : Loop.Cosets (k := K) J (CommAlgCat.of k L)) =
    QuotientGroup.mk x
  apply QuotientGroup.eq.mpr
  refine ⟨z, ?_⟩
  exact (eq_inv_mul_iff_mul_eq.mpr h.symm)

end BranchGrassmannian

open BranchGrassmannian

set_option maxHeartbeats 800000 in
/-- Geometric loop cosets and framed torsors descend along algebraically closed
field extensions for the units of the normalized spectral order. -/
theorem branchGrassmannian : BranchGrassmannianStatement.{u} := by
  intro k _ _ P hp hd hs
  obtain ⟨hf, hfr, hr, _⟩ := spectralNormalization P hp hd hs
  refine ⟨⟨Module.finBasisOfFinrankEq _ _ hr⟩, ?_⟩
  intro n d L _ _ _ f
  let J := groupScheme d
  have hc := cosets d (principal P hp hd hs) f
  have _ : AlgebraicGeometry.Smooth J.X.hom := FiniteFreeAlgebraUnits.smooth d
  have _ : AlgebraicGeometry.IsAffineHom J.X.hom := groupScheme_isAffineHom d
  refine ⟨hc, ?_⟩
  intro x
  obtain ⟨q, rfl⟩ := (Loop.fieldCosetComparison (k := CommRingCat.of k) J L
    (Or.inl inferInstance)).2 x
  obtain ⟨p, rfl⟩ := hc q
  exact ⟨_, Loop.ofCoset_natural (k := CommRingCat.of k) J f p⟩

end Langlands.Ngo.LinearSpringer
