import Langlands.Ngo.RegularCentralizerNormalForm
import Langlands.Ngo.RegularCentralizerDegeneration
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularGeometricProof
import Langlands.Ngo.StandardToralLiftProof
import Langlands.Ngo.RootEliminationProof
import Langlands.Ngo.PrincipalToralInvariantsProof
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.Lie.ElementCentralizerFieldBaseChange
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.StabilizerTransportProof

/-! # The regular centralizer normal form from a toral lift and the regular orbit

`regularCentralizerNormalForm` proves `RegularCentralizerNormalFormStatement`.
The characteristic of the given regular element `X` is lifted to a toral
vector `t` in standard position (`standardToralLift`), root elimination
conjugates `t + principalPlus p` to `t + partialPrincipalPlus p S`
(`rootElimination`), and the smooth orbit of the Kostant section conjugates the
regular element `t + principalPlus p` to `X` (`regularOrbit`). Dimensions of
centralizers are compared through the adjoint stabilizer fibres. -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- Isomorphic group schemes have underlying schemes of the same topological
Krull dimension. -/
private theorem group_dim_eq {S : Scheme.{u}} {B C : GroupScheme S} (e : B ≅ C) :
    topologicalKrullDim B.X.left = topologicalKrullDim C.X.left := by
  let : IsIso e.hom.hom.hom.left := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) e.hom
  exact IsHomeomorph.topologicalKrullDim_eq _ e.hom.hom.hom.left.homeomorph.isHomeomorph

/-- At a point over the original field the centralizer and the adjoint
stabilizer have the same dimension, with the comparison taken over `Spec k`. -/
theorem centralizer_dim_eq_fibre [LocallyOfFiniteType G.X.hom]
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (X : lieKernel G k) {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G)
    (hi : (Lie.elementCentralizer G X).IsRepresentedBy i) :
    topologicalKrullDim H.X.left =
      topologicalKrullDim (fibreGroup b (Lie.vectorPoints G k (Additive.ofMul X))).X.left := by
  have hr := hi.baseChange (algebraBaseMap k k)
  rw [← Lie.elementCentralizer_fieldBaseChange (E := k)] at hr
  have hX : Lie.kernelFieldExtension (K := k) G X =
      (Lie.kernelBaseChangeEquiv k k G k).symm X := by
    change (Lie.kernelBaseChangeEquiv k k G k).symm (lieKernelMap G (Algebra.ofId k k) X) = _
    rw [show Algebra.ofId k k = AlgHom.id k k by ext, lieKernelMap_id]
  rw [hX] at hr
  refine Eq.trans ?_ (group_dim_eq (hr.isoOfIsRepresentedBy
    (Lie.elementCentralizer_isRepresentedBy_fibre G b hb k X)))
  have he : algebraBaseMap k k = 𝟙 (Spec (CommRingCat.of k)) := by
    exact Spec.map_id _
  rw [he]
  exact group_dim_eq (GroupScheme.baseChangeIdIso H).symm

/-- If `Ad(v) Y = X`, then the centralizer of `Y` has a closed representative
whose dimension is that of the adjoint stabilizer fibre at `X`. -/
private theorem regular_conjugate_centralizer [LocallyOfFiniteType G.X.hom]
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (Y : Additive (lieKernel G k)) (X : lieKernel G k)
    (v : Lie.AffinePoints G k) (hv : adjoint G k v Y = Additive.ofMul X) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G),
      (Lie.elementCentralizer G Y.toMul).IsRepresentedBy i ∧
      topologicalKrullDim H.X.left =
        topologicalKrullDim (fibreGroup b (Lie.vectorPoints G k (Additive.ofMul X))).X.left := by
  let : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  obtain ⟨H, i, hi, _⟩ := Lie.elementCentralizer_isClosedRepresentable G Y.toMul
  have h : b.act v (Lie.vectorPoints G k Y) = Lie.vectorPoints G k (Additive.ofMul X) := by
    rw [hb k v Y, hv]
  obtain ⟨e, _, _⟩ := existsUnique_transport b h
  exact ⟨H, i, hi, (centralizer_dim_eq_fibre b hb _ i hi).trans (group_dim_eq e)⟩

variable [IsAlgClosed k]

/-- Every Lie element `X` has the characteristic of some `t + principalPlus p`
with `t` of principal degree zero, and `t + principalPlus p` is conjugate to
`t + partialPrincipalPlus p S` for a set `S` of simple roots with
`[t, partialPrincipalPlus p S] = 0`. -/
private theorem characteristic_lift
    (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) (hχ : IsCharacteristicMap p χ)
    (X : Additive (lieKernel G k)) :
    ∃ (g : Lie.AffinePoints G k) (t : Additive (lieKernel G k)) (S : Finset p.base.support),
      t ∈ principalGrade p 0 ∧ ⁅t, partialPrincipalPlus p S⁆ = 0 ∧
      adjoint G k g (t + principalPlus p) = t + partialPrincipalPlus p S ∧
      Lie.vectorPoints G k (t + principalPlus p) ≫ χ = Lie.vectorPoints G k X ≫ χ := by
  obtain ⟨e, he, rfl⟩ := hχ
  let a := (Lie.evaluation G k X).comp ((adjointInvariants G).val.comp e.symm.toAlgHom)
  obtain ⟨ξ, x, l, hx, hxa, hl, hz⟩ := standardToralLift p hc a
  obtain ⟨g, S, _, ht, hbr, hg⟩ := rootElimination p ξ l hl (fun i => by rw [← hx]; exact hz i)
  refine ⟨g, toralVector p ξ, S, ht, hbr, hg, ?_⟩
  have hm : IsCharacteristicMap p (characteristicMapOf p e) := ⟨e, he, rfl⟩
  rw [(principalToralInvariants p _ ht 1 one_ne_zero _ (principalPlus_mem_principalGrade p)).2 _ hm,
    toralVector, hm.toral_eq hx, toralCover, ← Functor.map_comp]
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    (x.comp (toralInvariants k p.rootDatum).val)).op = _
  rw [hxa, Lie.vectorPoints_apply, characteristicMapOf, ← Functor.map_comp]
  rfl

/-- The normal form used in the Jordan reduction of Ngô §2.3: a geometric Lie
element whose centralizer has dimension the rank is conjugate to a degree-zero
vector plus a commuting partial sum of the pinned simple root vectors, whose
centralizer has a closed representative of the same dimension. -/
theorem regularCentralizerNormalForm : RegularCentralizerNormalFormStatement.{u} := by
  intro k _ _ G _ p hc X H i hi hdim
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := Lie.adjointAction_act_vectorPoints G
  obtain ⟨e, he, _⟩ := chevalleyRestriction k G p hc
  let χ := characteristicMapOf p e
  have hχ : IsCharacteristicMap p χ := ⟨e, he, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection k G p hc χ hχ
  have ho := (regularOrbit k G p hc b hb χ hχ ε hε).2
  obtain ⟨g, t, S, ht, hbr, hg, heq⟩ := characteristic_lift p hc χ hχ
    (Additive.ofMul X)
  have hd := (centralizer_dim_eq_fibre b hb X i hi).symm.trans hdim
  have hX : Set.range (Lie.vectorPoints G k (Additive.ofMul X)).left ⊆ lieRegular p b := by
    rintro _ ⟨s, rfl⟩
    let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact ((lieRegularGeometric p b (Lie.vectorPoints G k (Additive.ofMul X)) s).2.2 hc hb).mpr hd
  obtain ⟨w, hw⟩ := ho.adjoint_conjugate hb hχ hε _ _
    (toral_add_principalPlus_regular p hc b hb t ht) hX heq
  have hv : adjoint G k (w * g⁻¹) (t + partialPrincipalPlus p S) = Additive.ofMul X := by
    rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, hw]
  obtain ⟨H', i', hi', hd'⟩ := regular_conjugate_centralizer b hb _ _ _ hv
  exact ⟨_, t, S, ht, hbr, hv, H', i', hi', hd'.trans hd⟩

end Langlands.Ngo

#print axioms Langlands.Ngo.regularCentralizerNormalForm
