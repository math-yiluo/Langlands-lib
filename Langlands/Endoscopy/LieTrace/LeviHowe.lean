import Langlands.Endoscopy.LieTrace.WeightedDescent
import Langlands.Endoscopy.LieTrace.ParabolicTest
import Langlands.Endoscopy.LieTrace.HoweInterpolation

/-! # The induction on Levi subgroups for Howe finiteness -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology
universe u v w

/-- A transform given by the parabolic integral of III.3(f). -/
def IsParabolicTransform {H V Y : Type u} [AddCommGroup V] [TopologicalSpace V]
    [AddCommGroup Y] [TopologicalSpace Y]
    (T : H → SchwartzBruhat V →ₗ[ℂ] SchwartzBruhat Y) : Prop :=
  ∃ (K N : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
    (_ : AddCommGroup N) (_ : TopologicalSpace N) (_ : T2Space N)
    (_ : MeasurableSpace (K × N)) (_ : OpensMeasurableSpace (K × N))
    (mKN : Measure (K × N)) (_ : IsFiniteMeasureOnCompacts mKN)
    (c : Y × N →+ V) (s : K → V ≃+ V) (w : H → K → ℂ),
    _root_.Topology.IsClosedEmbedding c ∧ Continuous (fun p : K × V => s p.1 p.2) ∧
    Continuous (fun p : K × V => (s p.1).symm p.2) ∧ (∀ x, IsLocallyConstant (w x)) ∧
    ∀ x f y, T x f y = ∫ p : K × N, f (s p.1 (c (y, p.2))) * w x p.1 ∂mKN

/-- The points have a common compact set of representatives. Each distribution
is supported on the closure of the saturation of every neighborhood of its point. -/
def OrbitNeighborhoodSupport (H : Type u) {V : Type u} [TopologicalSpace V] [SMul H V]
    {I : Type v} (X : I → V) (D : I → Module.Dual ℂ (SchwartzBruhat V)) : Prop :=
  (∃ C : Set V, IsCompact C ∧ ∀ i, ∃ y ∈ C, ∃ g : H, X i = g • y) ∧
  ∀ i, ∀ U ∈ 𝓝 (X i), ∀ f : SchwartzBruhat V,
    (∀ y ∈ U, ∀ g : H, f (g • y) = 0) → D i f = 0

/-- Support and the finite parabolic formula for conjugates give Howe finiteness
by induction on the dimension of the ambient Levi. -/
def LeviHoweStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {Λ : Type w} (G : Λ → GroupScheme (Spec (CommRingCat.of F)))
    [∀ j, IsAffineHom (G j).X.hom] [∀ j, LocallyOfFiniteType (G j).X.hom],
    (∀ j, IsConnectedReductive (G j)) →
    ∀ {I : Type v} (X : ∀ j, I → Space (G j))
      (D : ∀ j, I → Module.Dual ℂ (SchwartzBruhat (Space (G j)))),
      (∀ j, OrbitNeighborhoodSupport (rationalPoints (G j)) (X j) (D j)) →
      ∀ d : Λ → ℕ,
      (∀ j, ∃ (Q : Type) (_ : Fintype Q) (a : Q → Λ)
        (T : ∀ q, rationalPoints (G j) →
          SchwartzBruhat (Space (G j)) →ₗ[ℂ] SchwartzBruhat (Space (G (a q))))
        (A : I → SchwartzBruhat (Space (G j)) → ℂ),
        (∀ q, d (a q) < d j ∧ IsParabolicTransform (T q)) ∧
        ∀ (g : rationalPoints (G j)) (f f' : SchwartzBruhat (Space (G j))),
          (∀ z, f' (g • z) = f z) →
          ∀ i, D j i f' = A i f + ∑ q, D (a q) i (T q g f)) →
      ∀ j, HoweFinite (D j)

end Langlands.Endoscopy.LieTrace
