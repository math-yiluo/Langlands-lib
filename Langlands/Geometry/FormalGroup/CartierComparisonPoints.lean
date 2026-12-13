import Langlands.Geometry.FormalGroup.CartierPointDual
import Langlands.Geometry.FormalGroup.CartierPairingReduction
import Langlands.Geometry.FormalGroup.DieudonneCovectorFiniteLength
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-! # The injective comparison from a family of normalized series points -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism CartierSeries
attribute [local instance] coordinateCharP coordCocomm coordFinite

local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" p "," k "," T "]" => (ofGroupScheme p k (FinitePGroupScheme.G T)) →ₗ[WittVector p k]
  WittCovector.EventuallyZero p k k

/-- Series points indexed by covector-valued linear forms. Their weighted norms
are taken over a fixed extension field. -/
structure ComparisonPoints (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] (K : Type u) [Field K] [Algebra k K]
    [Algebra k (C p K)] [IsScalarTower k K (C p K)] where
  point (T : FinitePGroupScheme p k) (u : D[p,k,T]) : WithConv (A[T] →ₐ[k] C p k)
  normalized (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : A[T]) :
    coeff ((point T u).ofConv x) 0 = Coalgebra.counit (R := k) x
  norms (T : FinitePGroupScheme p k) (u : D[p,k,T]) : HasTrivialPointNorms (point T u) K
  detect (T : FinitePGroupScheme p k) (u : D[p,k,T]) : point T u = 1 → u = 0
  add (T : FinitePGroupScheme p k) (u v : D[p,k,T]) : point T (u + v) = point T u * point T v
  scale (T : FinitePGroupScheme p k) (u : D[p,k,T]) (c : k) :
    ∃ r : ℕ → k, r 0 = c ∧ ∃ hr : ∀ i, r (i+1)^p = r i,
      (point T (WittVector.teichmuller p c • u)).ofConv =
        (CartierSeries.scale (Weight.ofRoots p r hr)).comp (point T u).ofConv
  dualF (T : FinitePGroupScheme p k) (u : D[p,k,T]) (x : A[T]) (q : ℚ) :
    coeff ((point T (CartierDual.dualF p k (verschiebung p k A[T]) u)).ofConv x) q =
      (coeff ((point T u).ofConv (coordinateVerschiebung p k A[T] x)) q)^p
  dualV (T : FinitePGroupScheme p k) (u : D[p,k,T]) :
    (point T (CartierDual.dualV p k (frobenius p k A[T]) u)).ofConv =
      (dilate p k).comp (point T u).ofConv
  natural (T U : FinitePGroupScheme p k) (f : T.G ⟶ U.G) (u : D[p,k,T]) :
    point U (u.comp (pullbackCovector p k f)) =
      toConv ((point T u).ofConv.comp (pullback f.toMul).hom.toAlgHom)

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

private theorem smul_of_teichmuller {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (WittVector p k) M] [Module (WittVector p k) N]
    (g : M →+ N) (hg : ∀ (u : M) (c : k),
      g (WittVector.teichmuller p c • u) = WittVector.teichmuller p c • g u)
    (n : ℕ) (u : M) (hu : (p : WittVector p k)^n • u = 0) (w : WittVector p k) :
    g (w • u) = w • g u := by
  induction n generalizing u w with
  | zero =>
    rw [pow_zero, one_smul] at hu
    simp [hu]
  | succ n ih =>
    have hd : (p : WittVector p k) ∣ w - WittVector.teichmuller p (w.coeff 0) := by
      have h0 : Finset.Iic (0 : ℕ) = {0} := by ext; simp
      simpa [h0] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w 0
    obtain ⟨z, hz⟩ := hd
    rw [pow_succ, mul_smul] at hu
    have he := ih _ hu z
    simp only [Nat.cast_smul_eq_nsmul, map_nsmul] at he
    rw [sub_eq_iff_eq_add.mp hz, add_smul, map_add, add_smul, hg, mul_comm (p : WittVector p k), mul_smul,
      mul_smul]
    simp only [Nat.cast_smul_eq_nsmul, he]

variable {K : Type u} [Field K] [Algebra k K] [Algebra k (C p K)] [IsScalarTower k K (C p K)]

namespace ComparisonPoints

private theorem transport (T : FinitePGroupScheme p k) (a b : WithConv (A[T] →ₐ[k] C p k))
    (ha hb) (h : a = b) : dualCovector T a ha = dualCovector T b hb := by
  subst b
  rfl

variable (b : ComparisonPoints p k K)

private def additive (T : FinitePGroupScheme p k) : D[p,k,T] →+ ofGroupScheme p k T.dual.G :=
  AddMonoidHom.mk' (fun u => dualCovector T (b.point T u) (b.normalized T u)) (by
    intro u v
    have h : ∀ x, coeff ((b.point T u * b.point T v).ofConv x) 0 =
        Coalgebra.counit (R := k) x := by
      rw [← b.add]
      exact b.normalized T (u + v)
    exact (transport T _ _ _ h (b.add T u v)).trans (dualCovector_mul T _ _ _ _ h))

private theorem additive_teichmuller (T : FinitePGroupScheme p k) (u : D[p,k,T]) (c : k) :
    b.additive T (WittVector.teichmuller p c • u) =
      WittVector.teichmuller p c • b.additive T u := by
  obtain ⟨r, rfl, hr, h⟩ := b.scale T u c
  exact dualCovector_scale T _ _ (b.normalized T u) (b.normalized T _) r hr h

/-- The Witt-linear comparison obtained by projecting the series points. -/
def comparison (T : FinitePGroupScheme p k) :
    D[p,k,T] →ₗ[WittVector p k] ofGroupScheme p k T.dual.G where
  __ := b.additive T
  map_smul' w u := by
    obtain ⟨n, hn⟩ := T.killed
    apply smul_of_teichmuller (b.additive T) (b.additive_teichmuller T) n u _ w
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply, ← map_smul, pow_smul_eq_zero_of_group_nsmul_eq_zero p k T.G n hn,
      map_zero, LinearMap.zero_apply]

/-- Projecting the points gives the natural injection with the two operator laws. -/
theorem hasInjectiveComparison (b : ComparisonPoints p k K) : HasInjectiveComparison p k := by
  refine ⟨b.comparison, ?_, ?_, ?_⟩
  · intro T
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    exact b.detect T u (eq_one_of_dualCovector_eq_zero T _ (b.normalized T u) hu (b.norms T u))
  · intro T u
    exact ⟨dualCovector_frobenius T _ _ (b.normalized T u) (b.normalized T _) (b.dualF T u),
      dualCovector_dilate T _ _ (b.normalized T u) (b.normalized T _) (b.dualV T u)⟩
  · intro T U f u
    have h : ∀ x, coeff ((toConv ((b.point T u).ofConv.comp
        (pullback f.toMul).hom.toAlgHom)).ofConv x) 0 = Coalgebra.counit (R := k) x := by
      rw [← b.natural]
      exact b.normalized U _
    exact (transport U _ _ (b.normalized U _) h (b.natural T U f u)).trans
      (dualCovector_comp (T := T) (U := U) f _ (b.normalized T u) h)

end ComparisonPoints
end Langlands.DieudonneCovectors.CartierDual
