import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.Reductive.DerivedCentralIsogenyProof
import Langlands.GroupScheme.Reductive.MaximalCentralTorus
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Rank of a derived group in the presence of a central split torus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {k : Type u} [Field k]
  {M D : GroupScheme (Spec (CommRingCat.of k))}
  {A T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A field reductive group is the central product of its maximal central torus
and its actual derived subgroup. -/
theorem IsDerivedSubgroup.exists_maximalCentralRelativeTorus_product
    {d : D ⟶ M} (hd : IsDerivedSubgroup d) (hM : IsConnectedReductive M) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of k))) (z : Z ⟶ M)
      (hz : IsMaximalCentralRelativeTorus z),
      IsCentralIsogeny (prodHom z d (hz.2.1.commute_values d)) := by
  have hD := derivedSubgroupSemisimple k M D d hM hd
  have hgeo (s : Spec (CommRingCat.of k)) : IsSemisimple (geometricFiber D s) := by
    obtain ⟨f, hf⟩ := Spec.map_surjective (geometricPoint (Spec (CommRingCat.of k)) s)
    let : Algebra k (AlgebraicClosure ((Spec (CommRingCat.of k)).residueField s)) :=
      f.hom.toAlgebra
    have h := isSemisimpleFieldExtension k
      (AlgebraicClosure ((Spec (CommRingCat.of k)).residueField s)) D hD
    change IsSemisimple ((baseChange (Spec.map f)).obj D) at h
    simpa only [geometricFiber, hf] using h
  let Q := cocenterTorusQuotientData derivedMaximalTorusProductSurjectivity hM hd
  have hc := reductiveDerivedCentralIsogeny (Spec (CommRingCat.of k)) M hM.isReductive
  dsimp only at hc
  obtain ⟨Z, z, hz⟩ := hc.1
  have hp := (hc.2 D d hd.1 hd.isNormal hD.isConnectedReductive.isReductive hgeo
    Q.1.toGrp Q.2.1 Q.2.2.2.2.2.1.isRelativeTorus Q.2.2.2.2.1 Z z hz.2.1 hz).1
  exact ⟨Z, z, hz, hp⟩

/-- A closed central torus lies in a supplied split maximal torus, hence splits. -/
theorem IsTorus.isSplitTorus_of_central_closed_in_split_reductive
    {Z : GroupScheme (Spec (CommRingCat.of k))} (hZ : IsTorus Z)
    (hM : IsConnectedReductive M) (hs : HasSplitMaximalTorus M)
    (z : Z ⟶ M) (hzc : IsClosedSubgroup z) (hz : IsCentral z) : IsSplitTorus Z := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : Smooth M.X.hom := hM.smooth
  obtain ⟨T, t, hT, ht⟩ := hs
  let f := relativeMaximalTorusCentralFactor hM.isReductive hT.isTorus.isRelativeTorus
    t ht.2.1 ht.isFibrewiseMaximalTorus z hz
  have hf : f ≫ t = z := relativeMaximalTorusCentralFactor_comp _ _ _ _ _ _ _
  let Zc : CommGroupScheme (Spec (CommRingCat.of k)) := { Z with comm := hZ.isCommMonObj }
  exact hZ.isSplitTorus_of_closed_in_split (S := Zc) hT (Additive.ofMul f)
    (IsClosedSubgroup.of_comp ht.2.1 (hf.symm ▸ hzc))

private theorem finrank_lieKernel_tensor_of_split
    {X Y : GroupScheme (Spec (CommRingCat.of k))} (hX : IsSplitTorus X) (hY : IsSplitTorus Y) :
    haveI := hX.isAffineHom
    haveI := hY.isAffineHom
    haveI := (hX.tensor hY).isAffineHom
    Lie.dimension (X ⊗ Y) = Lie.dimension X + Lie.dimension Y := by
  let : IsAffineHom X.X.hom := hX.isAffineHom
  let : IsAffineHom Y.X.hom := hY.isAffineHom
  let : IsAffineHom (X ⊗ Y).X.hom := (hX.tensor hY).isAffineHom
  obtain ⟨I, hI, ⟨e⟩⟩ := hX
  obtain ⟨J, hJ, ⟨f⟩⟩ := hY
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom :=
    (isSplitTorus_splitTorus I).isAffineHom
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) J).X.hom :=
    (isSplitTorus_splitTorus J).isAffineHom
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) (I ⊕ J)).X.hom :=
    (isSplitTorus_splitTorus (I ⊕ J)).isAffineHom
  have hXdim := (Lie.targetEquiv e k).finrank_eq.trans (splitTorus.finrank_lieKernel I k)
  have hYdim := (Lie.targetEquiv f k).finrank_eq.trans (splitTorus.finrank_lieKernel J k)
  let E := (e ⊗ᵢ f) ≪≫ splitTorus.prodIso I J
  have hXYdim := (Lie.targetEquiv E k).finrank_eq.trans
    (splitTorus.finrank_lieKernel (I ⊕ J) k)
  simp only [Lie.dimension, hXYdim, hXdim, hYdim, Nat.card_sum]

/-- The sum of the dimensions of a central split torus and the split maximal
intersection in the derived group is bounded by the supplied maximal-torus dimension. -/
theorem IsDerivedSubgroup.exists_split_maximalTorus_with_rank_bound
    {d : D ⟶ M} (hd : IsDerivedSubgroup d) (hM : IsConnectedReductive M)
    (a : A.toGrp ⟶ M) (hA : IsSplitTorus A.toGrp) (ha : IsClosedSubgroup a) (hac : IsCentral a)
    (t : T.toGrp ⟶ M) (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of k))) (u : U.toGrp ⟶ D)
      (hU : IsSplitTorus U.toGrp), IsMaximalTorus u ∧
        (haveI := hA.isAffineHom
         haveI := hU.isAffineHom
         haveI := hT.isAffineHom
         Lie.dimension A.toGrp + Lie.dimension U.toGrp ≤ Lie.dimension T.toGrp) := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : Smooth M.X.hom := hM.smooth
  let : IsClosedImmersion d.hom.hom.left := hd.1
  let : Mono d.hom.hom := Over.mono_of_mono_left _
  let U := commutativeSubgroupIntersection t d
  let u : U.toGrp ⟶ D := commutativeSubgroupIntersectionSnd t d
  have hu := isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hM d hd t ht
  have hU : IsSplitTorus U.toGrp := hu.1.isSplitTorus_of_closed_in_split hT
    (Additive.ofMul (commutativeSubgroupIntersectionFst t d))
    (isClosedSubgroup_commutativeSubgroupIntersectionFst t d hd.1)
  refine ⟨U, u, hU, hu, ?_⟩
  let : IsAffineHom A.toGrp.X.hom := hA.isAffineHom
  let : IsAffineHom U.toGrp.X.hom := hU.isAffineHom
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  obtain ⟨Z, z, hz, hp⟩ := hd.exists_maximalCentralRelativeTorus_product hM
  have hZ := hz.2.2.1.isTorus.isSplitTorus_of_central_closed_in_split_reductive
    hM ⟨T, t, hT, ht⟩ z hz.1 hz.2.1
  let : IsClosedImmersion z.hom.hom.left := hz.1
  let r : (SubgroupFunctor.range z).IsRepresentedBy z := ⟨Over.mono_of_mono_left _, rfl⟩
  let f := r.factorHom a (hz.2.2.2 _ a ha hac hA.isTorus.isRelativeTorus)
  have hf : f ≫ z = a := r.factorHom_comp _ _
  let : IsClosedImmersion f.hom.hom.left := IsClosedSubgroup.of_comp hz.1 (hf.symm ▸ ha)
  let : Mono f.hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom Z.X.hom := hZ.isAffineHom
  let : Smooth Z.X.hom := hZ.smooth
  let := Lie.finiteDimensional_lieKernel Z
  have hdim : Lie.dimension A.toGrp ≤ Lie.dimension Z :=
    LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective f k)
  let I := subgroupIntersection d t
  let e : I ≅ U.toGrp := pullbackSymmetry d t
  have hI : IsSplitTorus I := IsSplitTorus.of_iso e hU
  let : IsAffineHom I.X.hom := hI.isAffineHom
  let : IsAffineHom (Z ⊗ I).X.hom := (hZ.tensor hI).isAffineHom
  let : Smooth (Z ⊗ I).X.hom := (hZ.tensor hI).smooth
  let : Smooth T.toGrp.X.hom := hT.smooth
  let htRel := hT.isTorus.isRelativeTorus
  let htFib := ht.isFibrewiseMaximalTorus
  let p := RelativeDerivedTorus.intersectionFactor hM.isReductive z hz.2.1 d htRel t ht.2.1 htFib
  have hp' := RelativeDerivedTorus.isCentralIsogeny_intersectionFactor
    hM.isReductive z hz.2.1 d htRel t ht.2.1 htFib hp
  have hpd : Lie.dimension (Z ⊗ I) = Lie.dimension T.toGrp :=
    Lie.finrank_kernel_eq_of_isogeny p hp'.isIsogeny
  have hid : Lie.dimension I = Lie.dimension U.toGrp := (Lie.targetEquiv e k).finrank_eq
  calc
    _ ≤ Lie.dimension Z + Lie.dimension U.toGrp := Nat.add_le_add_right hdim _
    _ = Lie.dimension (Z ⊗ I) := by rw [finrank_lieKernel_tensor_of_split hZ hI, hid]
    _ = _ := hpd

omit [Field k] in
/-- A rank bound for the actual derived subgroup of a split reductive group
with a given closed central split torus. -/
def TorusDerivedCentralRankStatement : Prop :=
  ∀ (F : Type u) [Field F]
    (M D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ M)
    (A T : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ M) (t : T.toGrp ⟶ M),
    IsDerivedSubgroup d → IsConnectedReductive M →
    ∀ (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus T.toGrp),
      IsClosedSubgroup a → IsCentral a → IsMaximalTorus t →
      ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (u : U.toGrp ⟶ D)
        (hU : IsSplitTorus U.toGrp), IsMaximalTorus u ∧
          (haveI := hA.isAffineHom
           haveI := hU.isAffineHom
           haveI := hT.isAffineHom
           Lie.dimension A.toGrp + Lie.dimension U.toGrp ≤ Lie.dimension T.toGrp)

omit [Field k] in
/-- The rank bound follows from the central-product isogeny for maximal tori. -/
theorem torusDerivedCentralRank : TorusDerivedCentralRankStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ hd hM hA hT ha hac ht =>
    hd.exists_split_maximalTorus_with_rank_bound hM _ hA ha hac _ hT ht

end Langlands.GroupScheme
