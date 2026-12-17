import Langlands.Ngo.LieRegularSemisimple
import Langlands.GroupScheme.StabilizerDimensionProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge
import Langlands.GroupScheme.Lie.DynamicPointCount

/-! # Regular semisimple vectors are regular -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

namespace RegularSemisimple

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom]

/-- The base change of the split maximal torus of a pinning to any field
extension has topological dimension equal to the rank of the character lattice. -/
theorem topologicalKrullDim_torus_baseChange (p : SplitPinning G) (K : Type u) [Field K]
    [Algebra k K] :
    topologicalKrullDim ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X.left =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  obtain ⟨r, hr⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    p.torus.toGrp.X.hom p.isSplitTorus.smooth p.isSplitTorus.connectedSpace
  have hrank : Module.finrank ℤ (characterLattice p.torus) = r := by
    rw [IsSplitTorus.finrank_characterLattice_eq_lieDimension p.isSplitTorus]
    exact Lie.dimension_eq_of_smoothOfRelativeDimension _ hr
  rw [hrank]
  have : SmoothOfRelativeDimension r p.torus.toGrp.X.hom := hr
  have : SmoothOfRelativeDimension r
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension r
      (pullback.snd p.torus.toGrp.X.hom (algebraBaseMap k K)))
  let e : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X := 1
  have : Nonempty ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X.left :=
    ⟨e.left (IsLocalRing.closedPoint K)⟩
  exact ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension K _
    ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X.hom r

/-- At a regular toral vector over a field the stabilizer of the adjoint
action has the dimension of the torus, given that the base-changed torus
represents the centralizer of the vector. -/
theorem topologicalKrullDim_fibreGroup_toralVector (p : SplitPinning G)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (K : Type u) [Field K] [Algebra k K] (ξ : lieKernel p.torus.toGrp K)
    (hrep : (Lie.elementCentralizer ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)
        ((Lie.kernelBaseChangeEquiv k K G K).symm (toralVector p ξ).toMul)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap k K)).map p.inclusion)) :
    topologicalKrullDim (fibreGroup b (Lie.vectorPoints G K (toralVector p ξ))).X.left =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) := by
  obtain ⟨-, hst⟩ := Lie.adjointElementStabilizer G b hb
  let e := (hst K (toralVector p ξ).toMul).1.isoOfIsRepresentedBy hrep
  let eS := (Over.forget _).mapIso ((Grp.forget _).mapIso e)
  rw [← topologicalKrullDim_torus_baseChange p K]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso eS).isHomeomorph

/-- Conjugate vectors over a field have stabilizers of the same dimension. -/
theorem topologicalKrullDim_fibreGroup_adjoint (b : SchemeAction G (Lie.vectorScheme G))
    (hb : Lie.RepresentsAdjoint G b) (K : Type u) [Field K] [Algebra k K]
    (a : Lie.AffinePoints G K) (v : Additive (lieKernel G K)) :
    topologicalKrullDim (fibreGroup b (Lie.vectorPoints G K (adjoint G K a v))).X.left =
      topologicalKrullDim (fibreGroup b (Lie.vectorPoints G K v)).X.left := by
  have : IsAffineHom (Lie.vectorScheme G).hom := (Lie.vectorPoints_spec G).1
  obtain ⟨e, -, -⟩ := (((fibreTransport b).2 (Lie.vectorPoints G K v)).2.2
    (Lie.vectorPoints G K (adjoint G K a v)) a (hb K a v)).1
  let eS := (Over.forget _).mapIso ((Grp.forget _).mapIso e)
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso eS).isHomeomorph).symm

/-- The regular semisimple open lies in the regular open, given transitivity
of the adjoint action on geometric regular semisimple fibres and the
representability of the centralizer of a regular toral vector by the torus. -/
theorem regularity {p : SplitPinning G} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    (_hc : GoodCharacteristic k p.base) (_hχ : IsCharacteristicMap p χ)
    (hrep : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
      (ξ : lieKernel p.torus.toGrp K) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K),
      IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
        (Lie.elementCentralizer ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)
          ((Lie.kernelBaseChangeEquiv k K G K).symm (toralVector p ξ).toMul)).IsRepresentedBy
          ((GroupScheme.baseChange (algebraBaseMap k K)).map p.inclusion))
    (horbit : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
      (c : toralInvariants k p.rootDatum →ₐ[k] K), IsUnit (c (rootDiscriminant k p.rootDatum)) →
      ∃ (ξ : lieKernel p.torus.toGrp K)
        (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K),
        IsToralTangent ξ x ∧ x.comp (toralInvariants k p.rootDatum).val = c ∧
        ∀ y : Additive (lieKernel G K), Lie.vectorPoints G K y ≫ χ =
          toralBasePoints k p.rootDatum K c →
          ∃ a : Lie.AffinePoints G K, adjoint G K a (toralVector p ξ) = y) :
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
      lieRegularSemisimple p χ ≤ lieRegular p b := by
  intro b hb
  change (lieRegularSemisimple p χ : Set (Lie.vectorScheme G).left) ⊆
    interior (lieRegularSet p b)
  refine interior_maximal ?_ (lieRegularSemisimple p χ).isOpen
  intro s hs
  let X := (Lie.vectorScheme G).left
  let K := AlgebraicClosure (X.residueField s)
  let m : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField s) K)) ≫ X.fromSpecResidueField s
  let : Algebra k K := (Spec.preimage (m ≫ (Lie.vectorScheme G).hom)).hom.toAlgebra
  let x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Lie.vectorScheme G :=
    Over.homMk m (by
      change m ≫ (Lie.vectorScheme G).hom =
        Spec.map (CommRingCat.ofHom (Spec.preimage (m ≫ (Lie.vectorScheme G).hom)).hom)
      rw [CommRingCat.ofHom_hom, Spec.map_preimage])
  let t : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hsub : Subsingleton (PrimeSpectrum K) :=
    ⟨fun a b => PrimeSpectrum.ext (by
      rw [Ideal.eq_bot_of_prime a.asIdeal, Ideal.eq_bot_of_prime b.asIdeal])⟩
  have : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left := hsub
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hxt : x.left t = s := by
    change (X.fromSpecResidueField s) _ = s
    exact X.fromSpecResidueField_apply s _
  let y := (Lie.vectorPoints G K).symm x
  have hy : Lie.vectorPoints G K y = x := (Lie.vectorPoints G K).apply_symm_apply x
  let c := (toralBasePoints k p.rootDatum K).symm (x ≫ χ)
  have hcy : Lie.vectorPoints G K y ≫ χ = toralBasePoints k p.rootDatum K c := by
    rw [hy]
    exact ((toralBasePoints k p.rootDatum K).apply_symm_apply (x ≫ χ)).symm
  have hu : IsUnit (c (rootDiscriminant k p.rootDatum)) := by
    refine (regularSemisimple_iff_unit (p := p) (χ := χ) y hcy).mp ?_
    refine top_unique fun t' _ => ?_
    have ht' : t' = t := Subsingleton.elim _ _
    rw [ht']
    change (Lie.vectorPoints G K y).left t ∈ lieRegularSemisimple p χ
    rw [hy, hxt]
    exact hs
  obtain ⟨ξ, z, hz, hzc, horb⟩ := horbit K c hu
  obtain ⟨a, ha⟩ := horb y hcy
  have hzu : IsUnit (z (rootDiscriminant k p.rootDatum).val) := by
    rw [← hzc] at hu
    exact hu
  change topologicalKrullDim ((stabProj b).left.fiber s) = _
  rw [← hxt, ← fibreDimension b x t, ← hy, ← ha, topologicalKrullDim_fibreGroup_adjoint b hb K,
    topologicalKrullDim_fibreGroup_toralVector p b hb K ξ (hrep K ξ z hz hzu)]

end RegularSemisimple

end Langlands.Ngo
