import Langlands.Endoscopy.Weighted.VectorStabilizerMap
import Langlands.Ngo.Counting.CompletedOrbitClass

/-! # Frobenius twists of Lie transporters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open ActionStabilizer StableOrbit LocalDuality GroupTheory Ngo.Counting
open scoped CategoryTheory.MonObj GeometricLie

universe u v
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {F K L : Type u} [Field F] [Field K] [Algebra F K] [Field L] [Algebra F L]
    {τ : Gal(L/F)} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {P : Type v} [CommGroup P] {s : P ≃* P}
    {φ : rationalPoints (baseChanged F L T.toGrp) →* P}
    {e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s)}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (i : T.toGrp ⟶ G)

/-- A transporter invariant specified by its cocycle after the torus inclusion. -/
def RepresentsClass (p : Points K G) (c : TorusH1 F K T) : Prop :=
  ∀ (z : TwistedConjugacy.Cocycle Gal(K/F) (Points K T.toGrp)) (hz : IsLocallyConstant z.val),
    (∀ σ : Gal(K/F), z.val σ ≫ i.hom.hom = p⁻¹ * (σ • p)) → lcClass z hz = c

private theorem compare_sections (ha : AgreesOnTransporters F K L τ T s φ e)
    {Z : Over (Spec (CommRingCat.of F))} [IsSeparated Z.hom] (b : SchemeAction G Z)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Z) (j : T.toGrp ≅ fibreGroup b x)
    (hj : j.hom ≫ fibreInclusion b x ≫ (baseChangeIdIso G).hom = i)
    (p : Points K G) (g : Points L G) (c : TorusH1 F K T) (hc : RepresentsClass i p c)
    (hp : b.act p (fixedSection K x).val = (fixedSection K y).val)
    (hg : b.act g (fixedSection L x).val = (fixedSection L y).val)
    (a : rationalPoints (baseChanged F L T.toGrp))
    (he : g⁻¹ * (τ • g) = baseChangeCoeffEquiv F L T.toGrp a ≫ i.hom.hom) :
    (e c).val = GroupTheory.twistClass s (φ a) := by
  let := galoisOnSections K Z
  let := actionOnSections K b
  let q : Transporter (Points K G) (fixedSection K x) :=
    ⟨p, show b.act p (fixedSection K x).val ∈ MulAction.fixedPoints Gal(K/F) _ from
      hp.symm ▸ (fixedSection K y).property⟩
  obtain ⟨z, hz, hzq, h⟩ := ha G Z b x j q
  have hzc : lcClass z hz = c := by
    apply hc z hz
    intro σ
    exact (coefficientStabilizer_points i b x j hj K (z.val σ)).symm.trans (hzq σ)
  rw [← hzc]
  exact h y g hp hg a (he.trans (coefficientStabilizer_points i b x j hj L _).symm)

/-- An ordinary Galois class and the twist class over the second field agree
under a transporter comparison, using the original torus inclusion. -/
theorem compare_lie [IsAffineHom G.X.hom] (ha : AgreesOnTransporters F K L τ T s φ e)
    (x y : RationalLie.Space G) (hi : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i)
    (p : Points K G) (g : Points L G) (c : TorusH1 F K T) (hc : RepresentsClass i p c)
    (hp : p • (extend K G x).val = (extend K G y).val)
    (hg : g • (extend L G x).val = (extend L G y).val)
    (a : rationalPoints (baseChanged F L T.toGrp))
    (he : g⁻¹ * (τ • g) = baseChangeCoeffEquiv F L T.toGrp a ≫ i.hom.hom) :
    (e c).val = GroupTheory.twistClass s (φ a) := by
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  exact compare_sections i ha (Lie.adjointAction G) (vectorSection x) (vectorSection y)
    (vectorStabilizer i x hi) (vectorStabilizer_comp i x hi) p g c hc
    ((vectorSection_act_iff K x y p).mpr hp) ((vectorSection_act_iff L x y g).mpr hg) a he

end Langlands.Endoscopy.Weighted.GeometricLie
