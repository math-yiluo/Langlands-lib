import Langlands.Endoscopy.Tempered.RelativeDilationStatement
import Langlands.Endoscopy.Tempered.DiagramDilationProof
import Langlands.Endoscopy.Tempered.SquareSplittingProof

/-! # Keeping the relative invariant fixed under square dilation -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie LieKernel.Instances

namespace KernelRows

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}

/-- Multiply the root data by the common square while keeping both the
transported dual element and the splitting value. -/
def scaleFactor {d : C.Diagram y x} (c : FactorChoice d) (a : Fˣ) :
    FactorChoice (scaleDiagram d a) where
  aData α := Units.map (algebraMap F K : F →* K) a ^ 2 * c.aData α
  values := by
    intro α hα
    exact (congrArg (algebraMap F K (a : F) ^ 2 * ·) (c.values α hα)).trans
      (rootValue_dilate d a α).symm
  sT := c.sT
  transport := c.transport
  I := c.I
  splitting := (squareSplitting C.sc.isCover.isConnectedReductive d.choice C.pinSC
    c.aData c.sT c.I a).mpr c.splitting

/-- The two diagrams may be scaled independently, with the same quotient
torus, relative cocycle and duality pairing. -/
theorem relativeAt_dilate {v : ℂ} (h : RelativeAt C y x y' x' v) (a b : Fˣ) :
    RelativeAt C (a ^ 2 • y) (a ^ 2 • x) (b ^ 2 • y') (b ^ 2 • x') v := by
  obtain ⟨d, d', c, c', U, l, r, z, hz, κ, t, hq, hc, hs, ht, he⟩ := h
  exact ⟨scaleDiagram d a, scaleDiagram d' b, scaleFactor c a, scaleFactor c' b,
    U, l, r, z, hz, κ, t, hq, hc, hs, ht, he⟩

end KernelRows

open KernelRows

theorem relativeDilation : RelativeDilationStatement := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C
  constructor
  · intro y x y' x' v a b
    refine ⟨fun h => ?_, fun h => relativeAt_dilate h a b⟩
    simpa only [inv_pow, inv_smul_smul] using relativeAt_dilate h a⁻¹ b⁻¹
  intro hu hG hS hH hRoots D hD
  obtain ⟨_, hi, hh⟩ := diagramDilation C D hD
  apply hh.mpr
  intro y _ x d a
  have hm := (hD.2.1 y x).mpr ⟨d⟩
  have hself : RelativeAt C y x y x 1 := by
    rw [← div_self ((D.support y x).mpr hm)]
    exact hD.2.2 y x y x hm hm
  have hone : RelativeAt C (a ^ 2 • y) (a ^ 2 • x) y x 1 := by
    simpa only [one_pow, one_smul] using relativeAt_dilate hself a 1
  obtain ⟨e, e', h₁⟩ := hone
  obtain ⟨f, f', h₂⟩ := hD.2.2 _ _ y x ((hi y x a).mpr hm) hm
  exact hu G S H hG hS hH C hRoots _ _ _ _ f e f' e' _ _ h₂ h₁

end Langlands.Endoscopy.Tempered
