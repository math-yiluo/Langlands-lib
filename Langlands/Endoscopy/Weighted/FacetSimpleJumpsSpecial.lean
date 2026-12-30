import Langlands.Endoscopy.Weighted.FacetSpecialBases
import Langlands.Endoscopy.Weighted.FacetCommonJumps
import Langlands.Endoscopy.Weighted.FacetAffinePosition
import Langlands.Endoscopy.Weighted.FacetJumpReflection
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof
import Langlands.GroupScheme.Rational.RelativeTitsCoxeterReduction
import Langlands.GroupScheme.Rational.KernelCentralizerRelativeReflection

/-! # Special bases from reflection representatives at simple relative jumps -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- A one-field criterion for specialness using only the depth-zero quotient
of the rational Lie filtration and a chamber in a maximal split apartment. -/
def SimpleJumpsSpecialStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ} {W : Words U} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy W → C.Realizes t → t.Position v →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
      {a : T.toGrp ⟶ C.G}, IsMaximalSplitTorus a →
      (∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) →
      ∀ {ν : cocharacterLattice T}, IsGenericCocharacter a ν →
        C.HasSimpleJumps v a ν → C.Special v

/-- The normalizer condition of specialness only needs the simple relative
reflections. The kernel of the relative Weyl projection acts trivially on the
torus and thus does not affect the required rational conjugation identities. -/
theorem simpleJumpsSpecial_of_jumpReflection (hj : JumpReflectionStatement.{i,x,y,r,u})
    (hk : FacetKPLatticeStatement.{i,x,y,r,u}) : SimpleJumpsSpecialStatement.{i,x,y,r,u} := by
  intro D R U k _ _ F _ _ _ _ A B P C t v W N hp hr hw ht hv T _ a ha hs ν hν hjump
  have := ha.isSplitSubtorus.mono
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have hroot : HasRelativeRootSystem a := relativeRootSystem F C.G C.redG T a ha
  have hcox := relativeWeylCoxeter F C.G C.redG T a ha ν hν
  have hsurj : Function.Surjective (subgroupRelativeWeylMap a (C.reflectionGroup v)) := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hcox.closure_simpleRelativeReflections_eq_top, Subgroup.closure_le]
    rintro w ⟨α, hα, href⟩
    obtain ⟨X, hX, h0, hpos⟩ := hjump α hα
    obtain ⟨n, hflip, hker, hn⟩ := hj hk hp hr hw ht hv ha hs hα.1.1 X hX h0 hpos
    have hnref := ha.1.1.isRelativeReflection_of_mem_kernelCentralizer a α hα.1.1 n hflip hker
    exact ⟨⟨n, hn⟩, hroot.eq_of_isRelativeReflection hnref href⟩
  refine ⟨T, inferInstance, a, ha, hs, fun n hn => ?_⟩
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG T a ha.isSplitSubtorus
  have hnN : n ∈ normalizerPoints a := by rw [hN]; exact hn
  obtain ⟨g, hg, z, hz, he⟩ := (subgroupRelativeWeylMap_surjective_iff a _).mp hsurj ⟨n, hnN⟩
  refine ⟨g, hg, C.fixes_of_mem_reflectionGroup hg, fun s => ?_⟩
  rw [hZ, Subgroup.mem_centralizer_iff] at hz
  have hcomm : rationalPoints.map a s * z = z * rationalPoints.map a s :=
    hz _ (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩)
  change n = g * z at he
  rw [he, mul_assoc g z (rationalPoints.map a s), ← hcomm, mul_inv_rev]
  group

/-- Apply the one-field criterion in both fields at the same position. -/
theorem facetSpecial_of_simpleJumps
    (h : SimpleJumpsSpecialStatement.{i,x,y,r,u}) (h' : SimpleJumpsSpecialStatement.{i,x,y,r,u'}) :
    FacetSpecialStatement.{i,x,y,r,u,u'} := by
  intro D R k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hw hw' ht ht' hC hE
  obtain ⟨T, _, a, ha, hs⟩ := hC
  obtain ⟨T', _, a', ha', hs'⟩ := hE
  obtain ⟨v, hv⟩ := ht.exists_position hp hr hw
  obtain ⟨w, ν, ν', hpos, hν, hν', hjump, hjump'⟩ :=
    CommonJumps.exists_common_jumps ha hs ha' hs' ht ht' hv
  exact exists_admissible_bases_of_special hp hr hw hw' ht ht' hpos
    (h hp hr hw ht hpos ha hs hν hjump)
    (h' hp hr hw' ht' hpos ha' hs' hν' hjump')

end Langlands.Endoscopy.Weighted.Facet
