import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.CameralComparison
import Langlands.GroupScheme.Lie.VectorSchemeProof

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

theorem toralVector_map (f : A →ₐ[k] B) (ξ : lieKernel p.torus.toGrp A) :
    toralVector p (lieKernelMap p.torus.toGrp f ξ) =
      Additive.ofMul (lieKernelMap G f (Additive.toMul (toralVector p ξ))) :=
  congrArg Additive.ofMul (lieKernelTarget_map p.inclusion f ξ)

/-- Tangent coordinates are compatible with base change of the test algebra. -/
theorem IsToralTangent.map {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hξ : IsToralTangent ξ x)
    (f : A →ₐ[k] B) : IsToralTangent (lieKernelMap p.torus.toGrp f ξ) (f.comp x) := by
  obtain ⟨e, he, hn⟩ := toralTangent k p.torus p.isSplitTorus
  have hx : e A ξ = x := IsToralTangent.unique (he A ξ) hξ
  rw [← hx, ← hn A B f ξ]
  exact he B _

end

section Conjugator

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

/-- A regular toral tangent vector lands in the regular open. -/
theorem range_toralVector_subset_lieRegular (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    {A : Type u} [CommRing A] [Algebra k A]
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    {ξ : lieKernel p.torus.toGrp A} (hξ : IsToralTangent ξ x) :
    Set.range (Lie.vectorPoints G A (toralVector p ξ)).left ⊆ lieRegular p b := by
  have h := (hχ.regularSemisimple_toral_iff hξ (1 : Lie.AffinePoints G A)).2 hx
  rw [map_one, Module.End.one_apply] at h
  rintro _ ⟨t, rfl⟩
  have ht : t ∈ (Lie.vectorPoints G A (toralVector p ξ)).left ⁻¹ᵁ lieRegularSemisimple p χ := by
    rw [h]; trivial
  exact (lieRegularSemisimpleProof k G p hc χ hχ).1 b hb ht

/-- Over a faithfully flat extension, every point of the regular open is conjugate to the
value of the Kostant section at its image under the characteristic map. -/
theorem exists_faithfullyFlat_regular_conjugator (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε)
    {A : Type u} [CommRing A] [Algebra k A]
    (v : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k A)) ⟶
      Lie.vectorScheme G)
    (hv : Set.range v.left ⊆ lieRegular p b) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (f : A →ₐ[k] A'),
      f.toRingHom.FaithfullyFlat ∧ ∃ g : Lie.AffinePoints G A',
        b.act g ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op ≫ v) =
          (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op ≫ v ≫ χ ≫ ε := by
  obtain ⟨hr, hsm, hsurj⟩ := (regularOrbit k G p hc b hb χ hχ ε hε).2
  set U := lieRegular p b
  set O := SchemeAction.liftToOpen U (ActionStabilizer.sectionOrbit b ε) hr
  set v' := SchemeAction.liftToOpen U v hv
  have h1 : O.left ≫ U.ι = (ActionStabilizer.sectionOrbit b ε).left := by
    rw [← SchemeAction.liftToOpen_comp U (ActionStabilizer.sectionOrbit b ε) hr, Over.comp_left]
    rfl
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine (Lie.vectorScheme G).left :=
    isAffine_of_isAffineHom (Lie.vectorScheme G).hom
  have : IsAffine (toralBase k p.rootDatum).left :=
    inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (G.X ⊗ toralBase k p.rootDatum).left := by
    rw [Over.tensorObj_left]
    infer_instance
  have : IsAffineHom O.left := by
    have : IsAffineHom (O.left ≫ U.ι) := by rw [h1]; infer_instance
    exact IsAffineHom.of_comp O.left U.ι
  have := hsm
  have := hsurj
  let P := pullback O.left v'.left
  have : IsAffine P := isAffine_of_isAffineHom (pullback.snd O.left v'.left)
  let φ := Spec.preimage (P.isoSpec.inv ≫ pullback.snd O.left v'.left)
  have hφ : Spec.map φ = P.isoSpec.inv ≫ pullback.snd O.left v'.left := Spec.map_preimage _
  have hff : φ.hom.FaithfullyFlat := by
    rw [← flat_and_surjective_SpecMap_iff, hφ]
    exact ⟨inferInstance, inferInstance⟩
  let A' : Type u := Γ(P, ⊤)
  let : Algebra k A' := (φ.hom.comp (algebraMap k A)).toAlgebra
  let f : A →ₐ[k] A' := { φ.hom with commutes' := fun _ => rfl }
  let ψ : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k A')) ⟶
      (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k A)) :=
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op
  have hψ : ψ.left = Spec.map φ := rfl
  let q : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k A')) ⟶
      G.X ⊗ toralBase k p.rootDatum :=
    Over.homMk (P.isoSpec.inv ≫ pullback.fst O.left v'.left) (by
      rw [Category.assoc, ← Over.w O, pullback.condition_assoc, Over.w v', ← Category.assoc,
        ← hφ, ← hψ]
      exact Over.w ψ)
  have hq : q ≫ O = ψ ≫ v' := by
    ext1
    change (P.isoSpec.inv ≫ pullback.fst O.left v'.left) ≫ O.left = ψ.left ≫ v'.left
    rw [Category.assoc, pullback.condition,
      ← Category.assoc, ← hφ, hψ]
  have hq' : q ≫ ActionStabilizer.sectionOrbit b ε = ψ ≫ v := by
    have h := congrArg (· ≫ SchemeAction.openSubschemeι U) hq
    simp only [Category.assoc, O, v', SchemeAction.liftToOpen_comp] at h
    exact h
  let g0 : Lie.AffinePoints G A' := q ≫ fst G.X (toralBase k p.rootDatum)
  have hsec : q ≫ ActionStabilizer.sectionOrbit b ε =
      b.act g0 ((q ≫ snd G.X (toralBase k p.rootDatum)) ≫ ε) := by
    simp only [ActionStabilizer.sectionOrbit, SchemeAction.act, comp_lift_assoc, Category.assoc,
      g0]
  have hc0 : q ≫ snd G.X (toralBase k p.rootDatum) = ψ ≫ v ≫ χ := by
    rw [← sectionOrbit_comp_of_invariant (hχ.adjoint_hom b hb) hε.1, reassoc_of% hq']
  refine ⟨A', inferInstance, inferInstance, f, hff, g0⁻¹, ?_⟩
  show b.act g0⁻¹ (ψ ≫ v) = ψ ≫ v ≫ χ ≫ ε
  rw [← hq', hsec, ← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one, hc0]
  simp only [Category.assoc]

/-- Over a faithfully flat extension, the Kostant section point of a regular
toral tangent vector is conjugate to that vector. -/
theorem exists_faithfullyFlat_conjugator (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε)
    {A : Type u} [CommRing A] [Algebra k A]
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (ξ : lieKernel p.torus.toGrp A) (hξ : IsToralTangent ξ x) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (f : A →ₐ[k] A'),
      f.toRingHom.FaithfullyFlat ∧ ∃ g : Lie.AffinePoints G A',
        Lie.vectorPoints G A' (G.adjoint A' g (toralVector p (lieKernelMap p.torus.toGrp f ξ))) =
          (algSpec (CommRingCat.of k)).map
            (CommAlgCat.ofHom ((f.comp x).comp (toralInvariants k p.rootDatum).val)).op ≫ ε := by
  obtain ⟨A', _, _, f, hff, g, hg⟩ := exists_faithfullyFlat_regular_conjugator hc hb hχ hε
    (Lie.vectorPoints G A (toralVector p ξ)) (range_toralVector_subset_lieRegular hc hb hχ hx hξ)
  refine ⟨A', inferInstance, inferInstance, f, hff, g, ?_⟩
  rw [← hb, toralVector_map, Lie.vectorPoints_naturality, hg,
    ← Category.assoc (Lie.vectorPoints G A (toralVector p ξ)) χ ε,
    show Lie.vectorPoints G A (toralVector p ξ) ≫ χ = _ from hχ.toral_eq hξ, toralCover]
  simp only [← Category.assoc, ← Functor.map_comp]
  rfl

end Conjugator

end Langlands.Ngo
