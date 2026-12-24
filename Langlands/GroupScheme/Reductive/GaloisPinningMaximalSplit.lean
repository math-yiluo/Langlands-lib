import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorel
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.AlgebraicGeometry.FieldExtensionAffineDescentProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # The largest split subtorus of a Galois pinning torus is a maximal split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.GaloisPinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance galoisPinningBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom :=
  MorphismProperty.baseChange_obj (P := @IsAffineHom) (algebraBaseMap k K) G.X inferInstance

/-- The torus of a Galois pinning is a torus over the ground field. -/
theorem isTorus_torus (d : GaloisPinningData k K G) : IsTorus d.torus.toGrp :=
  ⟨K, inferInstance, inferInstance, d.isSplitTorus⟩

/-- The torus of a Galois pinning is affine over the ground field. -/
theorem isAffine_torus (d : GaloisPinningData k K G) : IsAffine d.torus.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ d.isTorus_torus

/-- The torus of a Galois pinning of an affine group is a closed subgroup over the ground
field. -/
theorem isClosedSubgroup_inclusion [IsAffine G.X.left] (d : GaloisPinningData k K G) :
    IsClosedSubgroup d.inclusion := by
  have : IsAffine d.torus.X.left := d.isAffine_torus
  have : Flat (algebraBaseMap k K) := (fieldExtension_fpqc k K).2.1
  have : Surjective (algebraBaseMap k K) := (fieldExtension_fpqc k K).1
  exact IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap k K) d.isMaximalTorus.2.1

/-- The torus of a Galois pinning of an affine group locally of finite type is locally of
finite type. -/
theorem locallyOfFiniteType_torus [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData k K G) : LocallyOfFiniteType d.torus.toGrp.X.hom := by
  have : IsClosedImmersion d.inclusion.hom.hom.left := d.isClosedSubgroup_inclusion
  rw [← Over.w d.inclusion.hom.hom]
  infer_instance

variable [LocallyOfFiniteType G.X.hom]

/-- If the ordinary Galois action preserves the chosen base, the sum of the positive coroots
is Galois invariant. -/
theorem galoisRepresentation_positiveCorootSum (d : GaloisPinningData k K G)
    (hd : ∀ σ : K ≃ₐ[k] K, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)
    [Fintype d.rootIndex] (σ : K ≃ₐ[k] K) :
    cocharacterLattice.galoisRepresentation k K d.torus σ
        (BasedBorelExponent.positiveCorootSum d.rootDatum d.base) =
      BasedBorelExponent.positiveCorootSum d.rootDatum d.base := by
  have h := BasedBorelExponent.positiveCorootSum_coweightMap (P := d.rootDatum)
    (Q := d.rootDatum) d.base d.base (d.galoisAction σ⁻¹) (hd σ⁻¹)
  have hc : (d.galoisAction σ⁻¹).toHom.coweightMap =
      cocharacterLattice.galoisRepresentation k K d.torus σ := by
    change cocharacterLattice.galoisRepresentation k K d.torus σ⁻¹⁻¹ = _
    rw [inv_inv]
  rw [← hc]
  exact h

/-- If the ordinary Galois action preserves the chosen base, some ground-field cocharacter of
the torus becomes regular after base change. -/
theorem exists_regularCocharacter [IsGalois k K] [IsAffine G.X.left]
    (d : GaloisPinningData k K G)
    (hd : ∀ σ : K ≃ₐ[k] K, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) :
    ∃ ν : cocharacterLattice d.torus,
      IsRegularCocharacter (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj d.torus)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map d.inclusion)
        (cocharacterLattice.baseChange (algebraBaseMap k K) d.torus ν) := by
  classical
  have := Fintype.ofFinite d.rootIndex
  have := d.isReduced
  have : IsAffine d.torus.X.left := d.isAffine_torus
  have : IsAffineHom d.torus.X.hom := inferInstance
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices k K d.torus).2.2
    ⟨BasedBorelExponent.positiveCorootSum d.rootDatum d.base,
      fun σ => d.galoisRepresentation_positiveCorootSum hd σ⟩
  refine ⟨ν, ?_⟩
  have hν' : cocharacterLattice.baseChange (algebraBaseMap k K) d.torus ν =
      BasedBorelExponent.positiveCorootSum d.rootDatum d.base := congrArg Subtype.val hν
  rw [hν']
  intro α hα
  rw [← d.isRootDatum.2.1] at hα
  obtain ⟨a, rfl⟩ := hα
  rw [← d.isRootDatum.1]
  exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero d.rootDatum d.base a

omit [LocallyOfFiniteType G.X.hom] in
/-- A ground-field cocharacter of the torus that is regular after base change has its dynamic
centralizer inside the torus. -/
theorem centralizer_le_range [IsAffine G.X.left] (d : GaloisPinningData k K G)
    (ν : cocharacterLattice d.torus)
    (hν : IsRegularCocharacter (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj d.torus)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map d.inclusion)
        (cocharacterLattice.baseChange (algebraBaseMap k K) d.torus ν)) :
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.inclusion) ≤
      SubgroupFunctor.range d.inclusion := by
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc k K
  have : Surjective (algebraBaseMap k K) := hsurj
  have : Flat (algebraBaseMap k K) := hflat
  have : QuasiCompact (algebraBaseMap k K) := hqc
  have : IsClosedImmersion d.inclusion.hom.hom.left := d.isClosedSubgroup_inclusion
  have : Mono d.inclusion.hom.hom := Over.mono_of_mono_left _
  apply SubgroupFunctor.le_range_of_baseChange_le (algebraBaseMap k K)
  have h := centralizer_comp_eq_range_of_isRegular d.isConnectedReductive d.isSplitTorus
    ((GroupScheme.baseChange (algebraBaseMap k K)).map d.inclusion) d.isMaximalTorus _ hν
  rw [cocharacterLattice.groupHom_baseChange_dynamic, ← Dynamic.baseChangeCocharacter_comp,
    Dynamic.centralizer_baseChange, SubgroupFunctor.range_baseChangeHom] at h
  exact h.le

/-- If the ordinary Galois action preserves the chosen base, the centralizer of the largest
split subtorus of the torus lies in the torus. -/
theorem torusCentralizer_le_range [IsGalois k K] [IsAffine G.X.left]
    (d : GaloisPinningData k K G)
    (hd : ∀ σ : K ≃ₐ[k] K, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ d.torus.toGrp}
    (hi : IsLargestSplitSubtorus i) :
    torusCentralizer (i ≫ d.inclusion) ≤ SubgroupFunctor.range d.inclusion := by
  obtain ⟨ν, hν⟩ := d.exists_regularCocharacter hd
  obtain ⟨g, hg, -⟩ := hi.2 (Gm (Spec (CommRingCat.of k))) (CommGroupScheme.groupHom ν)
    isSplitTorus_gm
  have h := torusCentralizer_le_dynamicCentralizer (i ≫ d.inclusion) g
  rw [← Category.assoc, hg] at h
  exact h.trans (d.centralizer_le_range ν hν)

/-- If the ordinary Galois action preserves the chosen base, the largest split subtorus of the
torus is a maximal split torus of the group. -/
theorem isMaximalSplitTorus_comp [IsGalois k K] [IsAffine G.X.left]
    (d : GaloisPinningData k K G)
    (hd : ∀ σ : K ≃ₐ[k] K, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ d.torus.toGrp}
    (hi : IsLargestSplitSubtorus i) :
    IsMaximalSplitTorus (i ≫ d.inclusion) :=
  IsMaximalSplitTorus.comp_of_torusCentralizer_le_range hi.isMaximalSplitTorus
    d.isClosedSubgroup_inclusion (d.torusCentralizer_le_range hd hi)

end Langlands.GroupScheme.GaloisPinningData
