import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Rational transporter classes and rational Levi conjugacy of Lie endpoints -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open RationalLie StableOrbit
open scoped CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]

/-- Extending coefficients carries the adjoint action of a rational point to the
adjoint action of its extension. -/
theorem extend_smul (m : rationalPoints M) (y : Space M) :
    (extend K M (m • y)).val =
      GaloisPoint.extend F K M (AffineWeil.sectionsCoeffEquiv F M m) • (extend K M y).val :=
  adjoint_naturality M (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M m) y

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsGalois F K]

/-- Two transporters have the same rational class exactly when their rational
endpoints are conjugate under a rational point of the Levi. -/
theorem rationalClass_eq_iff (x : Space M) (g h : Transporter (Points K M) (extend K M x)) :
    rationalClass _ _ g = rationalClass _ _ h ↔
      ∃ m : rationalPoints M, m • endpoint K M x h = endpoint K M x g := by
  have key (m : rationalPoints M) :
      m • endpoint K M x h = endpoint K M x g ↔
        GaloisPoint.extend F K M (AffineWeil.sectionsCoeffEquiv F M m) •
            h.val • (extend K M x).val = g.val • (extend K M x).val := by
    rw [← extend_endpoint K M x h, ← extend_endpoint K M x g, ← extend_smul]
    exact ⟨fun e => congrArg (fun y => (extend K M y).val) e,
      fun e => Lie.lieKernelMapLinear_base_injective F K M e⟩
  unfold rationalClass
  rw [Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K M a.val).mpr a.property
    refine ⟨(AffineWeil.sectionsCoeffEquiv F M).symm b, (key _).mpr ?_⟩
    rw [MulEquiv.apply_symm_apply, hb]
    exact ha
  · rintro ⟨m, hm⟩
    exact ⟨⟨GaloisPoint.extend F K M (AffineWeil.sectionsCoeffEquiv F M m),
      fun σ => GaloisPoint.conjugate_extend F K M σ _⟩, (key m).mp hm⟩

/-- The orbit criterion for rational classes, and independence of the ambient
point of a class from the chosen transporter up to rational Levi conjugacy. -/
theorem rationalClassComparison {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] (i : M ⟶ G) (x : Space M) :
    ClassStatement (K := K) M G i x := by
  refine ⟨rationalClass_eq_iff K M x, fun A B c => ?_⟩
  obtain ⟨m, hm⟩ := (rationalClass_eq_iff K M x (B.repr c) (A.repr c)).mp
    ((B.class_repr c).trans (A.class_repr c).symm)
  exact ⟨m, by rw [point_eq, point_eq, ← target_smul, hm]⟩

end Langlands.Endoscopy.Weighted.GeometricLie
