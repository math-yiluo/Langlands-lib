import Langlands.Ngo.LieLocusDilation
import Langlands.Ngo.LieRegularProof
import Langlands.Ngo.CharacteristicDilationReduction
import Langlands.Ngo.CharacteristicDilation
import Langlands.Ngo.ToralDilationProof
import Langlands.GroupScheme.StabilizerScaling

/-! # Scalar invariance of the regular and regular semisimple loci -/

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))

theorem eq_adjointAction_of_represents (hb : Lie.RepresentsAdjoint G b) :
    b = Lie.adjointAction G := by
  apply ModObj.ext
  change b.hom = (Lie.adjointAction G).hom
  refine over_hom_ext (R := k) fun A _ _ w => ?_
  let g := w ≫ fst G.X (Lie.vectorScheme G)
  let x := w ≫ snd G.X (Lie.vectorScheme G)
  have h : b.act g x = (Lie.adjointAction G).act g x := by
    obtain ⟨ξ, hξ⟩ := (Lie.vectorPoints G A).surjective x
    rw [← hξ]
    exact (hb A g ξ).trans (Lie.adjointAction_act_vectorPoints G A g ξ).symm
  simpa only [SchemeAction.act, g, x, lift_comp_fst_snd] using h

theorem lieStabilizerScaling (hb : Lie.RepresentsAdjoint G b) :
    ∃! a : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp (stab b),
      IsStabilizerScaling b (Lie.dilationAction G) a := by
  rw [eq_adjointAction_of_represents b hb]
  exact stabilizerScaling _ _ fun t g x =>
    (Lie.adjointAction_dilationAction_commute G g t x).symm

theorem stabilizerDimension_dilation (hb : Lie.RepresentsAdjoint G b)
    [LocallyOfFiniteType G.X.hom] {T : Over (Spec (CommRingCat.of k))}
    (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X) (x : T ⟶ Lie.vectorScheme G) (z : T.left) :
    topologicalKrullDim ((stabProj b).left.fiber (((Lie.dilationAction G).act t x).left z)) =
      topologicalKrullDim ((stabProj b).left.fiber (x.left z)) := by
  obtain ⟨_, ha, _⟩ := lieStabilizerScaling b hb
  exact ha.dimension t x z

theorem dilation_invariant_lieRegular (hb : Lie.RepresentsAdjoint G b)
    (ho : IsOpen (lieRegularSet p b)) :
    (Lie.dilationAction G).IsInvariantOpen (lieRegular p b) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  apply SetLike.ext
  intro z
  let H := (Gm (Spec (CommRingCat.of k))).X
  let V := Lie.vectorScheme G
  change (Lie.dilationAction G).hom.left z ∈ (lieRegular p b : Set _) ↔
    (snd H V).left z ∈ (lieRegular p b : Set _)
  rw [lieRegular_eq_of_isOpen p b ho]
  have h := stabilizerDimension_dilation b hb (fst H V) (snd H V) z
  erw [SchemeAction.act, lift_fst_snd, Category.id_comp] at h
  exact iff_of_eq (congrArg (· = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)) h)

set_option maxHeartbeats 600000 in
private theorem toralRegular_affine_dilation (δ : ToralDilation k p.rootDatum)
    (A : Type u) [CommRing A] [Algebra k A]
    (t : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶
      (Gm (Spec (CommRingCat.of k))).X)
    (c : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ toralBase k p.rootDatum) :
    (δ.baseAction.act t c).left ⁻¹ᵁ toralRegular k p.rootDatum =
      c.left ⁻¹ᵁ toralRegular k p.rootDatum := by
  let e := toralBasePoints k p.rootDatum A
  let D := rootDiscriminant k p.rootDatum
  have he (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶
      toralBase k p.rootDatum) :
      y.left ⁻¹ᵁ toralRegular k p.rootDatum = PrimeSpectrum.basicOpen (e.symm y D) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    rfl
  rw [he, he]
  obtain ⟨a, rfl⟩ := (Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom).symm.surjective t
  obtain ⟨x, rfl⟩ := e.surjective c
  rw [e.symm_apply_apply]
  refine (congrArg PrimeSpectrum.basicOpen (δ.weight A a x)).trans ?_
  rw [PrimeSpectrum.basicOpen_mul]
  have hu (n : ℕ) : PrimeSpectrum.basicOpen (a.val ^ n) = ⊤ := by
    simpa only [iSup_singleton, Ideal.span_singleton_eq_top, a.isUnit.pow n, iff_true] using
      (PrimeSpectrum.iSup_basicOpen_eq_top_iff' (s := {a.val ^ n}))
  rw [hu, top_inf_eq]

theorem toralRegular_dilation (δ : ToralDilation k p.rootDatum)
    {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
    (c : T ⟶ toralBase k p.rootDatum) :
    (δ.baseAction.act t c).left ⁻¹ᵁ toralRegular k p.rootDatum =
      c.left ⁻¹ᵁ toralRegular k p.rootDatum := by
  apply SetLike.ext
  intro z
  let K : Type u := T.left.residueField z
  let : Algebra k K := algebraOfHom (T.left.fromSpecResidueField z ≫ T.hom)
  let w : specOver (R := k) K ⟶ T := pointOfHom (T.left.fromSpecResidueField z)
  have h := toralRegular_affine_dilation p δ K (w ≫ t) (w ≫ c)
  erw [← δ.baseAction.naturality] at h
  have h' := SetLike.ext_iff.mp h (IsLocalRing.closedPoint K)
  change w.left (IsLocalRing.closedPoint K) ∈ (δ.baseAction.act t c).left ⁻¹ᵁ _ ↔
    w.left (IsLocalRing.closedPoint K) ∈ c.left ⁻¹ᵁ _ at h'
  have hw : w.left (IsLocalRing.closedPoint K) = z := Scheme.fromSpecResidueField_apply z _
  rwa [hw] at h'

theorem dilation_invariant_lieRegularSemisimple (hd : CharacteristicDilationStatement.{u})
    (hc : GoodCharacteristic k p.base) (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
    (hχ : IsCharacteristicMap p χ) :
    (Lie.dilationAction G).IsInvariantOpen (lieRegularSemisimple p χ) := by
  obtain ⟨δ⟩ := (toralDilation k _ _ _ p.rootDatum).1
  let H := (Gm (Spec (CommRingCat.of k))).X
  let V := Lie.vectorScheme G
  have h := hd k G p hc χ hχ _ (Lie.vectorActions G).dilation_spec δ (fst H V) (snd H V)
  change (Lie.dilationAction G).act _ _ ≫ χ = _ at h
  erw [SchemeAction.act, lift_fst_snd, Category.id_comp] at h
  change ((Lie.dilationAction G).hom ≫ χ).left ⁻¹ᵁ toralRegular k p.rootDatum =
    (snd H V ≫ χ).left ⁻¹ᵁ toralRegular k p.rootDatum
  rw [h]
  exact toralRegular_dilation p δ (fst H V) (snd H V ≫ χ)

end

theorem lieLocusDilation_of_inputs (hr : LieRegularStatement.{u})
    (hd : CharacteristicDilationStatement.{u}) : LieLocusDilationStatement.{u} := by
  intro k _ G _ p hc b hb
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  exact ⟨lieStabilizerScaling b hb, stabilizerDimension_dilation b hb,
    dilation_invariant_lieRegular p b hb (hr k G p hc b hb).1,
    dilation_invariant_lieRegularSemisimple p hd hc⟩

theorem lieLocusDilation : LieLocusDilationStatement.{u} :=
  lieLocusDilation_of_inputs lieRegularStatement characteristicDilation

end Langlands.Ngo
