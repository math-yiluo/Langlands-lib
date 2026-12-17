import Langlands.Ngo.CameralEvaluationInjective
import Langlands.Ngo.CameralToralPart

/-! # Comparison on a test with a regular toral lift and a conjugator -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.SplitCharacterPoint Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj TensorProduct
universe u

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

private theorem point_of_values {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (h : IsSplitTorus T.toGrp) (f : Multiplicative (characterLattice T) →* Aˣ) :
    ∃ t : Lie.AffinePoints T.toGrp A, ∀ l, value l t = f (.ofAdd l) := by
  let φ := AddMonoidAlgebra.lift k A (characterLattice T) ((Units.coeHom A).comp f)
  refine ⟨Lie.affineMap T.toGrp φ (universalPoint h), fun l => Units.ext ?_⟩
  rw [value_affineMap, value_universalPoint, monomialUnit_val]
  simp [φ, Algebra.smul_def]

section General
variable {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {T V : Over (Spec (CommRingCat.of k))}
  (c : SchemeAction H (Lie.vectorScheme H)) (s : T ⟶ Lie.vectorScheme H) (U : Over T.left)

private theorem raw_inj [IsSeparated (Lie.vectorScheme H).hom] {a a' : U ⟶ (regularCentralizer c s).X}
    (h : (a ≫ (regularCentralizerInclusion c s).hom.hom).left ≫ pullback.fst H.X.hom T.hom =
      (a' ≫ (regularCentralizerInclusion c s).hom.hom).left ≫ pullback.fst H.X.hom T.hom) : a = a' := by
  have : Mono (regularCentralizerInclusion c s).hom.hom := (isClosedSubgroup_fibreInclusion c s).mono_overHom
  apply (cancel_mono (regularCentralizerInclusion c s).hom.hom).mp
  apply (baseChangePointsEquiv T.hom H U).injective
  exact Over.OverMorphism.ext h

private theorem raw_exists (d : (Over.map T.hom).obj U ≅ V) (v : V ⟶ T)
    (hd : d.inv ≫ basePoint U = v) (g : V ⟶ H.X) (hg : c.act g (v ≫ s) = v ≫ s) :
    ∃ a : U ⟶ (regularCentralizer c s).X, (a ≫ (regularCentralizerInclusion c s).hom.hom).left ≫
      pullback.fst H.X.hom T.hom = d.hom.left ≫ g.left := by
  let e := baseChangePointsEquiv T.hom H U
  let h := e.symm (d.hom ≫ g)
  have hm : h ∈ (SubgroupFunctor.range (regularCentralizerInclusion c s)).carrier U := by
    rw [mem_range_fibreInclusion_iff, show e h = d.hom ≫ g from e.apply_symm_apply _]
    have hev : d.hom ≫ v = basePoint U := by rw [← hd, Iso.hom_inv_id_assoc]
    rw [← hev, Category.assoc, ← c.naturality, hg]
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hm
  exact ⟨a, congrArg Over.Hom.left (show e (a ≫ (regularCentralizerInclusion c s).hom.hom) = d.hom ≫ g from
    (congrArg e ha).trans (e.apply_symm_apply _))⟩

end General

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  {j j' : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
  [Algebra (toralInvariants k p.rootDatum) A] [IsScalarTower k (toralInvariants k p.rootDatum) A]

local notation "S" => toralInvariants k p.rootDatum
local notation "U" => CommAlgCat.of (CommRingCat.of S) A
local notation "J" => regularCentralizer b ε
local notation "B" => toralAlgebra k (characterLattice p.torus)

private theorem conj_in_image (hb : Lie.RepresentsAdjoint G b)
    {g : Lie.AffinePoints G A} {ξ : lieKernel p.torus.toGrp A}
    (hg : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S A)).op ≫ ε)
    (t : Lie.AffinePoints p.torus.toGrp A) :
    ∃ a : affinePoints J U, (a ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
      pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (g * (t ≫ p.inclusion.hom.hom) * g⁻¹).left := by
  let d := Lie.affineBaseTestIso k S A
  let v := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S A)).op
  have hfix : b.act (g * (t ≫ p.inclusion.hom.hom) * g⁻¹) (v ≫ ε) = v ≫ ε := by
    rw [show v ≫ ε = _ from hg.symm, ← hb, ← fixed_iff_conj_fixed]
    rw [hb, toralVector_fixed]
  obtain ⟨a, ha⟩ := raw_exists b ε ((algSpec (CommRingCat.of S)).obj (op U)) d v
    (Over.OverMorphism.ext (Category.id_comp _)) _ hfix
  exact ⟨a, ha.trans (Category.id_comp _)⟩

omit [Algebra S A] [IsScalarTower k S A] in
private theorem conj_injective (g : Lie.AffinePoints G A) {t t' : Lie.AffinePoints p.torus.toGrp A}
    (h : g * (t ≫ p.inclusion.hom.hom) * g⁻¹ = g * (t' ≫ p.inclusion.hom.hom) * g⁻¹) : t = t' := by
  have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  exact (cancel_mono p.inclusion.hom.hom).mp (mul_left_cancel (mul_right_cancel h))

/-- Over a test admitting a lift and a transporter, evaluation and conjugation give
inverse descriptions of the comparison. -/
theorem IsComparison.split (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hj : IsComparison p b ε j) (x : B →ₐ[S] A)
    (hu : IsUnit (algebraMap S A (rootDiscriminant k p.rootDatum)))
    (g : Lie.AffinePoints G A) (hg : IsSectionConjugator p ε (x.restrictScalars k) g) :
    Function.Bijective (j.app U) ∧
      ∀ (j' : affinePointFunctor J ⟶ fixed k p.rootDatum), IsComparison p b ε j' →
        ∀ a, j'.app U a = j.app U a := by
  obtain ⟨I, hI, ⟨c⟩⟩ := p.isSplitTorus.exists_cocharacterCoordinates
  have := Module.Finite.equiv c.symm
  have := Module.Free.of_equiv c.symm
  have := Module.Finite.equiv p.rootDatum.toPerfPair.symm
  have := Module.Free.of_equiv p.rootDatum.toPerfPair.symm
  have := p.isReduced
  have : IsAffineHom (Lie.vectorScheme G).hom := (Lie.vectorPoints_spec G).1
  obtain ⟨ξ, hξ, hg⟩ := hg
  have hs : (x.restrictScalars k).comp (S).val = IsScalarTower.toAlgHom k S A := by
    ext r; exact x.commutes r
  rw [sectionValue, hs] at hg
  have he := hj.evalAt x hu ξ hξ g hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a a' ha
    obtain ⟨t, ht, ht'⟩ := he a
    obtain ⟨s, hst, hs'⟩ := he a'
    have ht_eq : t = s := ext_of_isSplitTorus p.isSplitTorus fun l => by
      rw [← ht' l, ← hs' l, ha]
    subst s
    exact raw_inj b ε ((algSpec (CommRingCat.of S)).obj (op U)) (ht.trans hst.symm)
  · intro y
    obtain ⟨t, ht⟩ := point_of_values p.isSplitTorus (evalPoint p.rootDatum x y)
    obtain ⟨a, ha⟩ := conj_in_image hb hg t
    obtain ⟨s, hs, hs'⟩ := he a
    have hst := conj_injective g (Over.OverMorphism.ext (hs.symm.trans ha))
    subst s
    refine ⟨a, evalPoint_injective hc x hu (MonoidHom.ext fun l => ?_)⟩
    exact (hs' l.toAdd).trans (ht _)
  · intro j' hj' a
    obtain ⟨t, ht, ht'⟩ := he a
    obtain ⟨s, hs, hs'⟩ := hj'.evalAt x hu ξ hξ g hg a
    have hst := conj_injective g (Over.OverMorphism.ext (hs.symm.trans ht))
    subst s
    exact evalPoint_injective hc x hu (MonoidHom.ext fun l =>
      (hs' l.toAdd).trans (ht' l.toAdd).symm)

end Langlands.Ngo.Cameral
