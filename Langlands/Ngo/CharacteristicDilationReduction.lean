import Langlands.Ngo.CharacteristicDilation
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.LieRegularSemisimple
import Langlands.Ngo.GenericDilation
import Langlands.Ngo.RootDiscriminantNonzero
import Langlands.GroupScheme.Torus.SplitCharacterPoint

/-! # Dilation from regular semisimple orbits -/

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.GmCoordinateAction
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {K : Type u} [Field K] [Algebra k K]

/-- The character differentials intertwine scaling by a scalar in the test algebra. -/
theorem IsToralTangent.dilate {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {A : Type u} [CommRing A] [Algebra k A] {ξ : lieKernel T.toGrp A}
    {x : toralAlgebra k (characterLattice T) →ₐ[k] A}
    (hx : IsToralTangent ξ x) (a : A) :
    IsToralTangent (lieKernelScale T.toGrp a ξ) (dilateToralPoint a x) := by
  intro α
  rw [dilateToralPoint_linear, hx, lieKernelScale_val]
  have h := SplitCharacterPoint.value_affineMap
    (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) a) α ξ.val
  exact (GeneralLinear.DualNumber.epsilonScale_snd a
    (Lie.characterValue α ξ.val : DualNumber A)).symm.trans (congrArg TrivSqZeroExt.snd h.symm)

private theorem dilation_value
    {d : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp (Lie.vectorScheme G)}
    (hd : Lie.RepresentsDilation G d) (t : Kˣ) (y : Additive (lieKernel G K)) :
    d.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) K) t) (Lie.vectorPoints G K y) =
      Lie.vectorPoints G K (t.val • y) := by
  rw [hd K]
  exact congrArg (fun u : Kˣ => Lie.vectorPoints G K (u.val • y))
    ((Gm.affinePointsEquiv (R := CommRingCat.of K)
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) K))).hom
      ).apply_symm_apply t)

private theorem dilated_toral_vector (t : K) (ξ : lieKernel p.torus.toGrp K) :
    t • toralVector p ξ = toralVector p (lieKernelScale p.torus.toGrp t ξ) := by
  exact congrArg Additive.ofMul (lieKernelScale_target p.inclusion t ξ)

private theorem toral_dilation (hχ : IsCharacteristicMap p χ)
    (δ : ToralDilation k p.rootDatum) (t : Kˣ) (ξ : lieKernel p.torus.toGrp K)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K} (hx : IsToralTangent ξ x) :
    Lie.vectorPoints G K (t.val • toralVector p ξ) ≫ χ =
    δ.baseAction.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) K) t)
      (Lie.vectorPoints G K (toralVector p ξ) ≫ χ) := by
  rw [dilated_toral_vector, toralVector, toralVector, hχ.toral_eq (hx.dilate t.val), hχ.toral_eq hx]
  exact (congrArg (fun q => q ≫ toralCover k p.rootDatum) (δ.linear K t x).symm).trans
    (δ.equivariant _ _)

private theorem equivariant_at [IsAlgClosed K] (hrs : LieRegularSemisimpleStatement.{u})
    (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    {d : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp (Lie.vectorScheme G)}
    (hd : Lie.RepresentsDilation G d) (δ : ToralDilation k p.rootDatum)
    (t : Kˣ) (y : Additive (lieKernel G K)) (c : toralInvariants k p.rootDatum →ₐ[k] K)
    (hy : Lie.vectorPoints G K y ≫ χ = toralBasePoints k p.rootDatum K c)
    (hu : IsUnit (c (rootDiscriminant k p.rootDatum))) :
    let z := unitPoint (C := CommAlgCat.of (CommRingCat.of k) K) t
    d.act z (Lie.vectorPoints G K y) ≫ χ = δ.baseAction.act z (Lie.vectorPoints G K y ≫ χ) := by
  obtain ⟨ξ, x, hx, _, hg⟩ := (hrs k G p hc χ hχ).2 K c hu
  obtain ⟨g, rfl⟩ := hg y hy
  dsimp only
  rw [dilation_value hd, ← map_smul (adjoint G K g), hχ.adjoint_eq, hχ.adjoint_eq]
  exact toral_dilation hχ δ t ξ hx

/-- On the geometric generic point, the invariant parameters still form
an injective point of the toral quotient. -/
private theorem generic_characteristic (hc : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (q : Lie.functionAlgebra G →ₐ[k] K)
    (hq : Function.Injective q) :
    ∃ c : toralInvariants k p.rootDatum →ₐ[k] K,
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op ≫ χ =
        toralBasePoints k p.rootDatum K c ∧ IsUnit (c (rootDiscriminant k p.rootDatum)) := by
  obtain ⟨e, _, rfl⟩ := hχ
  let i := (adjointInvariants G).val.comp e.symm.toAlgHom
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  refine ⟨q.comp i, ?_, isUnit_iff_ne_zero.mpr fun h => ?_⟩
  · exact ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom q).op
      (CommAlgCat.ofHom i).op).symm
  · exact rootDiscriminant_ne_zero_of_goodCharacteristic hc
      ((hq.comp hi) (h.trans (map_zero (q.comp i)).symm))

/-- The geometric description of the regular semisimple fibres implies
compatibility of the characteristic map with the two dilation actions. -/
theorem characteristicDilation_of_regularSemisimple (hrs : LieRegularSemisimpleStatement.{u}) :
    CharacteristicDilationStatement.{u} := by
  intro k _ G _ p hc χ hχ d hd δ T t x
  have : IsDomain (Lie.functionAlgebra G) := symmetricAlgebra_domain_over_field k _
  refine GenericDilation.equivariant (B := CommAlgCat.of (CommRingCat.of k) (Lie.functionAlgebra G))
    (D := CommAlgCat.of (CommRingCat.of k) (toralInvariants k p.rootDatum)) d δ.baseAction χ ?_ t x
  intro K _ _ _ u q hq
  obtain ⟨c, he, hu⟩ := generic_characteristic hc hχ q.hom hq
  obtain ⟨y, hy⟩ := (Lie.vectorPoints G K).surjective
    ((algSpec (CommRingCat.of k)).map q.op)
  rw [← hy]
  exact equivariant_at hrs hc hχ hd δ u y c (by rw [hy]; exact he) hu

theorem characteristicDilation : CharacteristicDilationStatement.{u} :=
  characteristicDilation_of_regularSemisimple lieRegularSemisimpleProof

end Langlands.Ngo
