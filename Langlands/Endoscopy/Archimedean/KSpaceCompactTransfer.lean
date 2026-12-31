import Langlands.Endoscopy.Archimedean.KSpaceTraceRows

/-! # Uniform compact bounds for real K-space transfer -/

noncomputable section
open AlgebraicGeometry
set_option autoImplicit false
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open PW.Levi GeometricTransfer SimultaneousTransfer GeometricTransfer.RealCusp
open scoped Classical SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

universe x l i b c z w a e r g h y t

/-- Compact control on the simultaneous transfer described by the orbital rows.
The measured conclusion uses the descent and Levi filtration hypotheses. -/
def KSpaceCompactTransferStatement : Prop :=
  ∀ {K : MW.KSpace} (C : KOrbital.Data K) (Z : KDiagram C)
    [∀ d, IsAffineHom (Z.upper d).J.X.hom]
    (R : ∀ d i, (C i).Rows (Z.upper d).E), (∀ d, RegularMatching C (Z.upper d) (R d)) →
  ∀ (k : Compacts C) (u : AuxiliaryCompacts Z)
    {G : Type g} {U : Type x} [Group G] [MulAction G U] [Finite G]
    {H : Z.E → Type h} {V : Z.E → Type y} [∀ d, Group (H d)] [∀ d, MulAction (H d) (V d)]
    (j : ∀ d, ParameterMap (H d) G (V d) U)
    (M : ∀ i, TraceModel.{0,0,x,l,i,b,c,z,w,a,e} (tests C k i) (Orbits G U))
    (N : ∀ d, StableModel.{0,0,h,y,l,i,b,c,z,w,a,e,r} (targets Z u d) (H d) (V d)),
    (∀ d y, MatchedTrace C (Z.upper d) (R d) k M ((j d).orbit ((N d).ν y))
      ((LinearMap.proj y).comp (N d).Ψ)) →
    (∃! L : ∀ d, KOrbital.I C →L[ℂ] (Z.upper d).SI,
      ∀ d, (Z.rows R d).IsTransfer (L d).toLinearMap) ∧
    ∀ L : ∀ d, KOrbital.I C →L[ℂ] (Z.upper d).SI,
      (∀ d, (Z.rows R d).IsTransfer (L d).toLinearMap) →
      let T := transfers Z k u L
      (∀ (s : Finset (Orbits G U)) (f : Source (tests C k)), ∃ f' : Source (tests C k),
        (∀ i, (M i).Φ (f' i) = (M i).cut ↑s (f i)) ∧
        ∀ d y, (N d).Ψ (T d f') y =
          if (j d).orbit ((N d).ν y) ∈ s then (N d).Ψ (T d f) y else 0) ∧
      Control (tests C k) (targets Z u) T ∧
      ∀ (A : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)) (B : A.Tori) (patches : Set A.Patch)
        (F : Layers Z.diagram) (P : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended),
        A.Descent B patches → A.Rows → F.Comparison (Z.tests L).toLinearMap P →
        Z.diagram.Covered → F.SourceGrading → F.TargetLeading → F.ProperDetection →
        F.ProperLifting → Z.MeasuredImage L ∧ BoundedImage Z k u L

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
