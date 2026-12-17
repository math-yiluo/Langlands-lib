import Langlands.Ngo.RegularCentralizerBorel
import Langlands.Ngo.BorelLineProof
import Langlands.GroupScheme.SectionOrbitSpecializationProof
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularGeometricProof
import Langlands.Ngo.LieLine
import Langlands.Ngo.RegularCentralizerNormalFormProof

/-! # Borel containment by specialization along a line

This module proves `RegularCentralizerBorelStatement` (Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 2.4.3). A regular point `X` of
the Lie algebra of a Borel is a translate of the Kostant section, and
`borelLine` gives a line `c ↦ X + c • v` in the same Lie algebra whose rational
stabilizers lie in the Borel for all but finitely many `c`. Specialization
along the smooth orbit of the Kostant section
(`ActionStabilizer.sectionOrbitSpecialization`) carries this containment to
the stabilizer of `X` on every test scheme, and `BorelSpecialization.centralizer_le`
identifies that stabilizer with the Lie-element centralizer. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme Filter
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Polynomial

namespace Langlands.Ngo
namespace BorelSpecialization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G B : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- Let `b` be an action of `G` on the Lie algebra scheme realizing the adjoint
representation. If on every test `W` over `Spec k` each point `g` of `G` fixing
the constant point `X` under `b` lies in the range of `j`, then the centralizer
`Lie.elementCentralizer G X` is contained in the range of `j` as a subgroup
functor. The centralizer has a closed representative, so affine tests suffice,
and on them centralizer membership is the adjoint equation. -/
theorem centralizer_le [LocallyOfFiniteType G.X.hom] (j : B ⟶ G)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (X : lieKernel G k)
    (h : ∀ {W : Over (Spec (CommRingCat.of k))}
      (f : W ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))
      (g : W ⟶ G.X), b.act g (f ≫ Lie.vectorPoints G k (Additive.ofMul X)) =
        f ≫ Lie.vectorPoints G k (Additive.ofMul X) → g ∈ (SubgroupFunctor.range j).carrier W) :
    Lie.elementCentralizer G X ≤ SubgroupFunctor.range j := by
  have ha (A : Type u) [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A)
      (hg : g ∈ (Lie.elementCentralizer G X).carrier _) :
      g ∈ (SubgroupFunctor.range j).carrier _ := by
    apply h ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Algebra.ofId k A)).op) g
    rw [← Lie.vectorPoints_naturality, hb]
    exact congrArg (Lie.vectorPoints G A) ((Lie.mem_elementCentralizer_adjoint_iff G X g).mp hg)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨H, i, hi, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable G X
  apply SubgroupFunctor.le_of_closed_isRepresentedBy_of_affine_tests i hi hcl
  intro A f g hg
  let : Algebra k A := (Spec.preimage f).hom.toAlgebra
  let U := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))
  have hU : U.hom = f := Spec.map_preimage f
  let e : U ≅ Over.mk f := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ f = U.hom
    simpa only [Category.id_comp] using hU.symm)
  have hm := ha A (e.hom ≫ g) ((Lie.elementCentralizer G X).comp_mem e.hom hg)
  simpa only [Iso.inv_hom_id_assoc] using (SubgroupFunctor.range j).comp_mem e.inv hm

end BorelSpecialization

open BorelSpecialization LieLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Ngô, Lemma 2.4.3: over an algebraically closed field in good
characteristic, the centralizer of a regular element of the Lie algebra of a
Borel is contained in that Borel, as subgroup functors on all test schemes. -/
theorem regularCentralizerBorel : RegularCentralizerBorelStatement.{u} := by
  intro k _ _ G _ p hc B H j hj X i hi hdim hX
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := Lie.adjointAction_act_vectorPoints G
  obtain ⟨e, he, _⟩ := chevalleyRestriction k G p hc
  let χ := characteristicMapOf p e
  have hχ : IsCharacteristicMap p χ := ⟨e, he, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection k G p hc χ hχ
  have ho := (regularOrbit k G p hc b hb χ hχ ε hε).2
  have hd := (centralizer_dim_eq_fibre b hb X i hi).symm.trans hdim
  let t := Additive.ofMul X
  have hr : Set.range (Lie.vectorPoints G k t).left ⊆ lieRegular p b := by
    rintro _ ⟨s, rfl⟩
    let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact ((lieRegularGeometric p b (Lie.vectorPoints G k t) s).2.2 hc hb).mpr hd
  obtain ⟨q, hq⟩ := ho.exists_translate (j := Spec.map (CommRingCat.ofHom (algebraMap k k)))
    (hχ.adjoint_hom b hb) hε.1 (Lie.vectorPoints G k t) hr
  obtain ⟨v, _, hv⟩ := borelLine p hc j hj t hX
  let : Smooth (lineBase k).hom := smooth_lineBase k
  apply BorelSpecialization.centralizer_le j b hb X
  intro W f g hg
  have hs := sectionOrbitSpecialization j hj.isClosedSubgroup b χ ε (family t v)
    (hχ.adjoint_hom b hb) hε.1
    ho.smooth (by
      intro U hU
      obtain ⟨c, hcU, hcv⟩ := LieLine.dense hv U hU
      refine ⟨parameter c, hcU, ?_⟩
      intro g hg
      rw [parameter_family, hb] at hg
      exact hcv g ((Lie.vectorPoints G k).injective hg)) (W := W)
  have h0 : parameter (0 : k) ≫ family t v = Lie.vectorPoints G k t := by
    rw [parameter_family, zero_smul, add_zero]
  refine hs (f ≫ parameter (0 : k)) (f ≫ q) ?_ g ?_
  · rw [Category.assoc f _ (family t v), h0, Category.assoc f _ χ, Category.assoc f _ ε,
      ← b.naturality, hq]
  · rwa [Category.assoc, h0]

end Langlands.Ngo

#print axioms Langlands.Ngo.regularCentralizerBorel
