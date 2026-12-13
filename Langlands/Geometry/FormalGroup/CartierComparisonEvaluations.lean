import Langlands.Geometry.FormalGroup.CartierComparisonPoints
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineReconstruction
import Langlands.Geometry.FormalGroup.DieudonneCovectorCoordinateRecursion
import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebungRing

/-! # Reconstructing comparison points from evaluations of primitive covectors -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism CartierSeries WittCovector
attribute [local instance] coordinateCharP coordCocomm coordFinite

local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" p "," k "," T "]" => (ofGroupScheme p k (FinitePGroupScheme.G T)) →ₗ[WittVector p k]
  WittCovector.EventuallyZero p k k

/-- Intertwiners representing the desired point evaluations. The compatibility
with the operators on forms is separate from the intertwining in the argument. -/
structure ComparisonEvaluations (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] where
  g (T : FinitePGroupScheme p k) (u : D[p,k,T]) : ofGroupScheme p k T.G →ₗ[WittVector p k]
    Full p (C p k)
  frobenius (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : ofGroupScheme p k T.G) :
    g T u (DieudonneCovectors.frobenius p k A[T] x) = Full.frobenius (k := k) (g T u x)
  verschiebung (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : ofGroupScheme p k T.G) :
    g T u (DieudonneCovectors.verschiebung p k A[T] x) = Full.verschiebung (k := k) (g T u x)
  normalized (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : ofGroupScheme p k T.G) (j : ℕ) :
    coeff ((g T u x).coeff j) 0 = 0
  detect (T : FinitePGroupScheme p k) (u : D[p,k,T]) : g T u = 0 → u = 0
  add (T : FinitePGroupScheme p k) (u v : D[p,k,T]) : g T (u + v) = g T u + g T v
  scale (T : FinitePGroupScheme p k) (u : D[p,k,T]) (c : k) :
    ∃ r : ℕ → k, r 0 = c ∧ ∃ hr : ∀ i, r (i+1)^p = r i, ∀ x,
      g T (WittVector.teichmuller p c • u) x =
        Full.map (CartierSeries.scale (Weight.ofRoots p r hr)) (g T u x)
  dualF (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : ofGroupScheme p k T.G) (j : ℕ) (q : ℚ) :
    coeff ((g T (CartierDual.dualF p k (DieudonneCovectors.verschiebung p k A[T]) u) x).coeff j) q =
      (coeff ((g T u (DieudonneCovectors.verschiebung p k A[T] x)).coeff j) q)^p
  dualV (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : ofGroupScheme p k T.G) :
    g T (CartierDual.dualV p k (DieudonneCovectors.frobenius p k A[T]) u) x =
      Full.map (dilate p k) (g T u x)
  natural (T U : FinitePGroupScheme p k) (f : T.G ⟶ U.G) (u : D[p,k,T]) (x : ofGroupScheme p k U.G) :
    g U (u.comp (pullbackCovector p k f)) x = g T u (pullbackCovector p k f x)

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

namespace ComparisonEvaluations

private def residue : C p k →ₐ[k] k where
  toFun x := coeff x 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := coeff_mul_zero x y
  commutes' c := by simp

private def twistPoint (T : FinitePGroupScheme p k) (a : A[T] →ₐ[k] C p k) : A[T] →ₐ[k] C p k where
  __ := (CartierSeries.map p (_root_.frobenius k p)).comp
    (a.toRingHom.comp (coordinateVerschiebungRingHom p k A[T]))
  commutes' c := by
    change CartierSeries.map p (_root_.frobenius k p)
      (a (coordinateVerschiebung p k A[T] (algebraMap k A[T] c))) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, coordinateVerschiebung_one,
      ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes]
    apply CartierSeries.ext
    intro q
    rw [coeff_map, coeff_algebraMap, coeff_algebraMap]
    split
    · exact (_root_.frobeniusEquiv k p).apply_symm_apply c
    · exact map_zero _

variable (b : ComparisonEvaluations p k) (h : PrimitiveAffinePointReconstructionStatement p k)
    (T : FinitePGroupScheme p k) (u : D[p,k,T])

private def reconstruct (h : PrimitiveAffinePointReconstructionStatement p k)
    (T : FinitePGroupScheme p k) (u : D[p,k,T]) : WithConv (A[T] →ₐ[k] C p k) :=
  toConv (h T _ (b.g T u) (b.frobenius T u) (b.verschiebung T u)).choose

private theorem spec (x : ofGroupScheme p k T.G) :
    Full.map (b.reconstruct h T u).ofConv x.val = b.g T u x :=
  (h T _ (b.g T u) (b.frobenius T u) (b.verschiebung T u)).choose_spec.1 x

private theorem unique (a : A[T] →ₐ[k] C p k)
    (ha : ∀ x : ofGroupScheme p k T.G, Full.map a x.val = b.g T u x) :
    (b.reconstruct h T u).ofConv = a :=
  (h T _ (b.g T u) (b.frobenius T u) (b.verschiebung T u)).unique (b.spec h T u) ha

private theorem normalized_point (z : A[T]) :
    coeff ((b.reconstruct h T u).ofConv z) 0 = Coalgebra.counit (R := k) z := by
  let e : WithConv (A[T] →ₐ[k] k) := 1
  have he (x : ofGroupScheme p k T.G) : Full.map e.ofConv x.val = 0 :=
    map_one (evaluate x : WithConv (A[T] →ₐ[k] k) →* _)
  have heq : residue.comp (b.reconstruct h T u).ofConv = e.ofConv := by
    refine (h T k (pointEvaluation p k T e.ofConv) (pointEvaluation_frobenius p k T e.ofConv)
      (pointEvaluation_verschiebung p k T e.ofConv)).unique ?_ (fun _ => rfl)
    intro x
    rw [pointEvaluation_apply, he, Full.map_comp, LinearMap.comp_apply, b.spec]
    apply Full.ext
    intro j
    exact b.normalized T u x j
  change (residue.comp (b.reconstruct h T u).ofConv) z = _
  rw [heq]
  rfl

private theorem twist_point :
    (b.reconstruct h T (CartierDual.dualF p k (DieudonneCovectors.verschiebung p k A[T]) u)).ofConv =
      twistPoint T (b.reconstruct h T u).ofConv := by
  apply b.unique
  intro x
  apply Full.ext
  intro j
  apply CartierSeries.ext
  intro q
  change coeff (CartierSeries.map p (_root_.frobenius k p)
    ((b.reconstruct h T u).ofConv (coordinateVerschiebung p k A[T] (x.val.coeff j)))) q = _
  rw [coeff_map, ← verschiebung_coeff_eq_coordinateVerschiebung, b.dualF, ← b.spec h]
  rfl

/-- Affine reconstruction converts the evaluation laws into the corresponding
point laws. The weighted norm identities are supplied over the extension field. -/
def points (b : ComparisonEvaluations p k) (K : Type u) [Field K] [Algebra k K]
    [Algebra k (C p K)] [IsScalarTower k K (C p K)]
    (h : PrimitiveAffinePointReconstructionStatement p k)
    (hn : ∀ (T : FinitePGroupScheme p k) (u : D[p,k,T]) (a : A[T] →ₐ[k] C p k),
      (∀ x : ofGroupScheme p k T.G, Full.map a x.val = b.g T u x) →
        HasTrivialPointNorms (toConv a) K) : ComparisonPoints p k K where
  point := b.reconstruct h
  normalized := b.normalized_point h
  norms T u := hn T u _ (b.spec h T u)
  detect T u hu := by
    apply b.detect T u
    apply LinearMap.ext
    intro x
    rw [← b.spec h, hu]
    exact map_one (evaluate x : WithConv (A[T] →ₐ[k] C p k) →* _)
  add T u v := by
    apply WithConv.ext
    apply b.unique
    intro x
    rw [b.add, LinearMap.add_apply, ← b.spec h, ← b.spec h T v]
    exact map_mul (evaluate x) (b.reconstruct h T u) (b.reconstruct h T v)
  scale T u c := by
    obtain ⟨r, hr, hroot, he⟩ := b.scale T u c
    refine ⟨r, hr, hroot, b.unique h T _ _ ?_⟩
    intro x
    rw [Full.map_comp, LinearMap.comp_apply, b.spec, he]
  dualF T u x q := by
    rw [b.twist_point]
    exact coeff_map p (_root_.frobenius k p) _ _
  dualV T u := by
    apply b.unique
    intro x
    rw [Full.map_comp, LinearMap.comp_apply, b.spec, b.dualV]
  natural T U f u := by
    apply WithConv.ext
    apply b.unique
    intro x
    rw [b.natural, ← b.spec h T u]
    rfl

end ComparisonEvaluations
end Langlands.DieudonneCovectors.CartierDual
