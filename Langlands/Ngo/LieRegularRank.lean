import Langlands.Ngo.LieRegularOpenness
import Langlands.Ngo.ToralCentralizer
import Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus
import Langlands.GroupScheme.Lie.AdjointElementStabilizerProof
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.StabilizerDimensionProof
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Centralizer dimension at toral elements and their specializations -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

/-- Inclusion on affine tests compares the dimensions of closed subgroup schemes. -/
theorem dim_le_of_closed_subgroup {K : Type u} [Field K]
    {H B C : GroupScheme (Spec (CommRingCat.of K))} [IsAffine B.X.left]
    {i : B ⟶ H} (hi : IsClosedSubgroup i) (j : C ⟶ H)
    (h : ∀ (A : Type u) [CommRing A] [Algebra K A] (t : Lie.AffinePoints B A),
      (t ≫ i.hom.hom) ∈ (SubgroupFunctor.range j).carrier _) :
    topologicalKrullDim B.X.left ≤ topologicalKrullDim C.X.left := by
  let R := CommRingCat.of K
  let A := ((algΓ R).obj B.X).unop
  let e := Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus.coordinateIso R B.X
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp (h A e.inv)
  let l := e.hom ≫ a
  have hl : l ≫ j.hom.hom = i.hom.hom := by
    dsimp only [l]
    rw [Category.assoc, ha, Iso.hom_inv_id_assoc]
  have : IsClosedImmersion i.hom.hom.left := hi
  have hle : Topology.IsInducing (j.hom.hom.left ∘ l.left) := by
    change Topology.IsInducing (l ≫ j.hom.hom).left
    rw [hl]
    exact i.hom.hom.left.isClosedEmbedding.isInducing
  exact (hle.of_comp l.left.continuous j.hom.hom.left.continuous).topologicalKrullDim_le

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (hb : Lie.RepresentsAdjoint G b) {K : Type u} [Field K] [Algebra k K]

/-- The rank is bounded by the dimension of the torus over any field extension. -/
theorem rank_le_torus_dim (K : Type u) [Field K] [Algebra k K] :
    (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) ≤
      topologicalKrullDim ((GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp).X.left := by
  let := p.isSplitTorus.isAffineHom
  let := p.isSplitTorus.smooth
  let T := (GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp
  let : IsAffineHom T.X.hom := inferInstanceAs (IsAffineHom (pullback.snd _ _))
  let : Smooth T.X.hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have he : Module.finrank ℤ (characterLattice p.torus) =
      Module.finrank K (Additive (lieKernel T K)) := by
    rw [p.isSplitTorus.finrank_characterLattice_eq_lieDimension, Lie.dimension,
      (Lie.kernelBaseChangeLinearEquiv k K p.torus.toGrp K).finrank_eq,
      ← (Lie.kernelScalarExtension p.torus.toGrp K).finrank_eq, Module.finrank_baseChange]
  rw [he, Lie.finrank_kernel_cast_eq_ringKrullDim T]
  dsimp only
  rw [ringKrullDim_stalk_eq_coheight]
  rw [← Order.coheight_orderIso (irreducibleSetEquivPoints (α := T.X.left)).symm]
  exact Order.coheight_le_krullDim _

include hb in
/-- All toral points, singular ones included, have stabilizer of dimension at least rank. -/
theorem rank_le_toral_fiber (ξ : lieKernel p.torus.toGrp K) (t : Spec (CommRingCat.of K)) :
    (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) ≤
      topologicalKrullDim ((stabProj b).left.fiber
        ((Lie.vectorPoints G K (toralVector p ξ)).left t)) := by
  let := p.isConnectedReductive.smooth
  let := p.isSplitTorus.isAffineHom
  let v := toralVector p ξ
  let x := Lie.vectorPoints G K v
  let T := (GroupScheme.baseChange (algebraBaseMap k K)).obj p.torus.toGrp
  let : IsAffineHom T.X.hom := inferInstanceAs (IsAffineHom (pullback.snd _ _))
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  rw [← fibreDimension b x t]
  refine (rank_le_torus_dim p K).trans (dim_le_of_closed_subgroup
    (p.isMaximalTorus.2.1.baseChange (algebraBaseMap k K)) (fibreInclusion b x) ?_)
  intro A _ _ a
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply ((Lie.adjointElementStabilizer G b hb).2 K v.toMul).2 A _ |>.mpr
  rw [Lie.affineBaseChangeEquiv_target]
  let f := IsScalarTower.toAlgHom k K A
  have hx : lieKernelMapLinear G f v = toralVector p (lieKernelMap p.torus.toGrp f ξ) :=
    congrArg Additive.ofMul (lieKernelHom_map p.inclusion f ξ).symm
  erw [hx]
  exact toralVector_fixed p _ _

include hb in
/-- A generic conjugate of a toral element supplies the rank bound everywhere. -/
theorem rank_le_stabilizerDimension_of_dominance
    (hdom : ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (g : Lie.AffinePoints G L)
      (ξ : lieKernel p.torus.toGrp L),
      Function.Injective (Lie.evaluation G L (adjoint G L g (toralVector p ξ))))
    (x : (Lie.vectorScheme G).left) :
    (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) ≤
      topologicalKrullDim ((stabProj b).left.fiber x) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : LocallyOfFiniteType (stabilizerGroup b).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  obtain ⟨L, _, _, g, ξ, hi⟩ := hdom
  let t : Spec (CommRingCat.of L) := (⊥ : PrimeSpectrum L)
  let v := toralVector p ξ
  let z := Lie.vectorPoints G L v
  have hspec : (Lie.vectorPoints G L (adjoint G L g v)).left t ⤳ x := by
    let e := Lie.evaluation G L (adjoint G L g v)
    change PrimeSpectrum.comap e.toRingHom ⊥ ⤳ (x : PrimeSpectrum (Lie.functionAlgebra G))
    rw [← PrimeSpectrum.le_iff_specializes, ← PrimeSpectrum.asIdeal_le_asIdeal]
    change Ideal.comap e.toRingHom ⊥ ≤ _
    rw [Ideal.comap_bot_of_injective e.toRingHom hi]
    exact bot_le
  refine le_trans ?_ (fiberDimension_mono (stabilizerGroup b) hspec)
  rw [← hb L g v]
  change _ ≤ topologicalKrullDim ((stabProj b).left.fiber (b.hom.left ((lift g z).left t)))
  rw [stabilizerDimension_act]
  have he : (snd G.X (Lie.vectorScheme G)).left ((lift g z).left t) = z.left t :=
    congrArg (fun j => j.left t) (lift_snd g z)
  rw [he]
  exact rank_le_toral_fiber p b hb ξ t

end Langlands.Ngo
