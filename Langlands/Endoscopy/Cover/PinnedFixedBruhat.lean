import Langlands.Geometry.Building.ChevalleyWeylAlignment
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.Endoscopy.Cover.PinnedFixedTorusLift
import Langlands.GroupScheme.Rational.ChevalleySystemSigns
import Langlands.GroupScheme.Rational.SteinbergCanonicalGaloisTransport
import Langlands.GroupScheme.Rational.BruhatCellProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.PointDecomposition
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.SplitExistence.ShortRoots
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.LinearAlgebra.RootDatumZeroFace

/-! # Bruhat factors fixed by pinned automorphisms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.Geometry.Building.ChevalleyWeylAlignment

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace SplitPinning

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

local instance pinnedFixedBruhatMono : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono
local instance pinnedFixedBruhatReduced : p.rootDatum.IsReduced := p.isReduced
local instance pinnedFixedBruhatTorsionFree : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
  SplitExistence.ChevalleyData.isTorsionFree_weight p.rootDatum
local instance pinnedFixedBruhatFintype : Fintype p.rootIndex := Fintype.ofFinite _

/-! ### Pinned automorphisms permute the pinned lifts of the simple reflections -/

namespace Iso

variable (θ : p.Iso p)

/-- A pinned automorphism carries the pinned lift of the simple reflection `s_a` to the pinned
lift of `s_{θ a}`. -/
theorem titsNormalizerPoint_map (a : p.base.support) :
    rationalPoints.map θ.groupIso.hom (p.titsNormalizerPoint a : rationalPoints G) =
      (p.titsNormalizerPoint (θ.simpleIndex a) : rationalPoints G) := by
  set x := p.normalizedSimpleRootParametrizations a with hxdef
  set y := p.normalizedSimpleRootParametrizations (θ.simpleIndex a) with hydef
  have hunit : rationalPoints.map θ.groupIso.hom x.unitPoint = y.unitPoint :=
    θ.map_rationalPoint a 1
  have hroot : characterLattice.congr θ.torusIso (-(p.rootDatum.root a)) =
      -(p.rootDatum.root (θ.simpleIndex a)) := by
    rw [characterLattice.congr_apply, Preadditive.comp_neg, ← characterLattice.congr_apply,
      θ.root_eq]
    rfl
  have hx := x.oppositeFactorPair_spec
  have hq : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root (θ.simpleIndex a))
      y.unitPoint (rationalPoints.map θ.groupIso.hom x.oppositeFactorPair.1,
        rationalPoints.map θ.groupIso.hom x.oppositeFactorPair.2) := by
    refine ⟨?_, ?_, ?_⟩
    · have h := RelativeRoot.comp_mem_subgroup_of_transport θ.torusIso θ.groupIso.hom θ.square
        (-(p.rootDatum.root a)) hx.1
      rw [hroot] at h
      exact h
    · have h := RelativeRoot.comp_mem_subgroup_of_transport θ.torusIso θ.groupIso.hom θ.square
        (-(p.rootDatum.root a)) hx.2.1
      rw [hroot] at h
      exact h
    · rw [← hunit, ← map_mul, ← map_mul]
      exact (mem_normalizerPoints_transport_iff θ.torusIso θ.groupIso θ.square _).mpr hx.2.2
  have he := y.eq_oppositeFactorPair hq
  change rationalPoints.map θ.groupIso.hom x.reflectionRepresentative.point =
    y.reflectionRepresentative.point
  rw [x.reflectionRepresentative_point, y.reflectionRepresentative_point, map_mul, map_mul, hunit,
    ← he]

/-- Words in the simple reflections transported by `θ` evaluate to the conjugate permutation. -/
theorem wordPerm_map_simpleIndex (x : List p.base.support) :
    wordPerm p.base (x.map θ.simpleIndex) =
      θ.indexEquiv * wordPerm p.base x * θ.indexEquiv⁻¹ := by
  have hs := isWeylLike_indexEquiv θ.rootDatumAut
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, wordPerm_cons, wordPerm_cons, ih]
    have heq : simplePerm p.base (θ.simpleIndex a) =
        θ.indexEquiv * simplePerm p.base a * θ.indexEquiv⁻¹ := by
      change p.rootDatum.reflectionPerm (θ.indexEquiv a) = _
      exact (hs.conj a).symm
    rw [heq]
    group

/-- A pinned automorphism whose index permutation commutes with a Weyl permutation `w` fixes the
pinned reduced-word representative of `w`. -/
theorem pinnedWeylRepresentative_map (w : weylPerms p.base)
    (hw : θ.indexEquiv * (w : Equiv.Perm p.rootIndex) * θ.indexEquiv⁻¹ = w) :
    rationalPoints.map θ.groupIso.hom (pinnedWeylRepresentative p w : rationalPoints G) =
      (pinnedWeylRepresentative p w : rationalPoints G) := by
  let f := (normalizerPoints p.inclusion).subtype
  let t (a : p.base.support) : rationalPoints G := f (p.titsNormalizerPoint a)
  have hbraid : Langlands.Group.SatisfiesBraidRelations (wsimple p.base) t := by
    intro a b
    have h := congrArg f (titsNormalizerPoint_satisfiesBraidRelations p a b)
    simpa only [map_list_prod, List.map_map, t, Function.comp_def] using h
  let y := (reducedWord p.base w).map θ.simpleIndex
  have hy : wordPerm p.base y = (w : Equiv.Perm p.rootIndex) := by
    rw [θ.wordPerm_map_simpleIndex, wordPerm_reducedWord, hw]
  have hlen : y.length = invCount p.base (w : Equiv.Perm p.rootIndex) := by
    rw [List.length_map, length_reducedWord]
  have he : f (pinnedWeylRepresentative p w) = braidSection p.base t w := by
    unfold pinnedWeylRepresentative braidSection
    rw [map_list_prod, List.map_map]
    rfl
  change rationalPoints.map θ.groupIso.hom (f (pinnedWeylRepresentative p w)) =
    f (pinnedWeylRepresentative p w)
  rw [he]
  calc rationalPoints.map θ.groupIso.hom (braidSection p.base t w)
      = ((reducedWord p.base w).map (rationalPoints.map θ.groupIso.hom ∘ t)).prod := by
        unfold braidSection
        rw [map_list_prod, List.map_map]
    _ = (y.map t).prod := by
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro a _
        exact θ.titsNormalizerPoint_map a
    _ = braidSection p.base t w := (braidSection_eq p.base hbraid w y hy hlen).symm

end Iso

/-! ### An invariant generic cocharacter -/

variable (p) in
open Classical in
/-- The sum `2ρ^∨` of the positive coroots of `p`. -/
def positiveCorootSum : cocharacterLattice p.torus :=
  ∑ j ∈ Finset.univ.filter p.base.IsPos, p.rootDatum.coroot j

/-- The pairing of a root with `2ρ^∨` is twice its height. -/
theorem latticePairing_positiveCorootSum (i : p.rootIndex) :
    latticePairing p.torus (p.rootDatum.root i) p.positiveCorootSum = 2 * p.base.height i := by
  have hsum : latticePairing p.torus (p.rootDatum.root i) p.positiveCorootSum =
      SplitExistence.posCorootSum p.base (p.rootDatum.root i) := by
    rw [positiveCorootSum, map_sum, ← p.isRootDatum.1]
    rfl
  rw [hsum]
  obtain ⟨f, -, -, hf⟩ := p.base.exists_root_eq_sum_int i
  rw [RootPairing.Base.height_eq_sum hf, hf, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_zsmul, SplitExistence.posCorootSum_root p.base hj, smul_eq_mul, mul_comm]

variable (p) in
/-- `2ρ^∨` is a generic cocharacter of the pinned torus. -/
theorem isGenericCocharacter_positiveCorootSum :
    IsGenericCocharacter p.inclusion p.positiveCorootSum := by
  intro α hα
  obtain ⟨i, rfl⟩ : ∃ i, p.rootDatum.root i = α := by
    rw [← Set.mem_range, p.isRootDatum.2.1]
    exact hα
  rw [latticePairing_positiveCorootSum]
  exact mul_ne_zero two_ne_zero (p.base.height_ne_zero i)

/-- Pinned automorphisms fix `2ρ^∨`. -/
theorem Iso.positiveCorootSum_congr (θ : p.Iso p) :
    cocharacterLattice.congr θ.torusIso p.positiveCorootSum = p.positiveCorootSum := by
  rw [cocharacterLattice.congr_apply, positiveCorootSum, Preadditive.sum_comp]
  simp_rw [← cocharacterLattice.congr_apply, θ.coroot_eq]
  refine Finset.sum_equiv θ.indexEquiv (fun j => ?_) (fun j _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Langlands.LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based p.base
    θ.rootDatumAut θ.simple_iff j).symm

variable (p) in
/-- The cocharacter `2ρ^∨ : 𝔾_m → G`. -/
def positiveCorootGm : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G :=
  CommGroupScheme.groupHom p.positiveCorootSum ≫ p.inclusion

/-- Pinned automorphisms fix the cocharacter `2ρ^∨`. -/
theorem Iso.positiveCorootGm_comp (θ : p.Iso p) :
    p.positiveCorootGm ≫ θ.groupIso.hom = p.positiveCorootGm := by
  rw [positiveCorootGm, Category.assoc, θ.square, ← Category.assoc]
  conv_rhs => rw [← θ.positiveCorootSum_congr]
  rfl

/-! ### Dynamic subgroups of `2ρ^∨` -/

omit [IsAffineHom G.X.hom] in
/-- An automorphism fixing a cocharacter preserves its rational parabolic points. -/
theorem map_mem_parabolic_of_comp {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (e : G ≅ G)
    (hχ : χ ≫ e.hom = χ) {g : rationalPoints G} (hg : g ∈ RationalPoint.parabolic χ) :
    rationalPoints.map e.hom g ∈ RationalPoint.parabolic χ := by
  have h := Dynamic.parabolic_eq_comap_of_iso χ e
  rw [hχ] at h
  change g ∈ (Dynamic.parabolic χ).carrier _ at hg
  rw [h] at hg
  exact hg

omit [IsAffineHom G.X.hom] in
/-- An automorphism fixing a cocharacter preserves its rational unipotent points. -/
theorem map_mem_unipotent_of_comp {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (e : G ≅ G)
    (hχ : χ ≫ e.hom = χ) {g : rationalPoints G} (hg : g ∈ RationalPoint.unipotent χ) :
    rationalPoints.map e.hom g ∈ RationalPoint.unipotent χ := by
  have h := Dynamic.unipotent_eq_comap_of_iso χ e
  rw [hχ] at h
  change g ∈ (Dynamic.unipotent χ).carrier _ at hg
  rw [h] at hg
  exact hg

omit [IsAffineHom G.X.hom] in
/-- An automorphism fixing a cocharacter preserves its rational Levi points. -/
theorem map_mem_levi_of_comp {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (e : G ≅ G)
    (hχ : χ ≫ e.hom = χ) {g : rationalPoints G} (hg : g ∈ RationalPoint.levi χ) :
    rationalPoints.map e.hom g ∈ RationalPoint.levi χ := by
  have h := Dynamic.centralizer_eq_comap_of_iso χ e
  rw [hχ] at h
  change g ∈ (Dynamic.centralizer χ).carrier _ at hg
  rw [h] at hg
  exact hg

omit [IsAffineHom G.X.hom] in
theorem oppositeCocharacter_comp {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} (e : G ≅ G)
    (hχ : χ ≫ e.hom = χ) : Dynamic.oppositeCocharacter χ ≫ e.hom = Dynamic.oppositeCocharacter χ := by
  rw [Dynamic.oppositeCocharacter, Category.assoc, hχ]

variable (p) in
/-- The rational Levi points of `2ρ^∨` are the rational points of the pinned torus. -/
theorem levi_positiveCorootGm :
    RationalPoint.levi p.positiveCorootGm =
      (SubgroupFunctor.range p.inclusion).carrier (Over.mk (𝟙 _)) := by
  have h1 := genericCentralizer k G p.isConnectedReductive p.torus p.inclusion
    (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) p.positiveCorootSum
    (p.isGenericCocharacter_positiveCorootSum)
  have h2 := maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion
    p.isMaximalTorus
  change (Dynamic.centralizer (CommGroupScheme.groupHom p.positiveCorootSum ≫ p.inclusion)).carrier
    _ = _
  rw [h1, h2]

variable (p) in
/-- The rational points centralizing the pinned torus are its rational points. -/
theorem centralizerPoints_eq_range :
    centralizerPoints p.inclusion = (SubgroupFunctor.range p.inclusion).carrier (Over.mk (𝟙 _)) := by
  rw [← torusCentralizer_carrier_base,
    maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus]

theorem centralizerPoints_le_normalizerPoints :
    centralizerPoints p.inclusion ≤ normalizerPoints p.inclusion :=
  fun _ hn => ⟨CategoryTheory.Iso.refl _, hn⟩

/-! ### The permutation of the roots induced by a normalizer point -/

variable (p) in
/-- The permutation of the root indices of `p` induced by a normalizer point of the torus. -/
def normalizerRootIndexPerm : normalizerPoints p.inclusion →* Equiv.Perm p.rootIndex :=
  p.isRootDatum.relativeRootEquiv.symm.permCongrHom.toMonoidHom.comp
    ((relativeWeylRootPermutation p.inclusion).comp (QuotientGroup.mk' _))

theorem root_normalizerRootIndexPerm (n : normalizerPoints p.inclusion) (j : p.rootIndex) :
    p.rootDatum.root (p.normalizerRootIndexPerm n j) =
      weylAction p.inclusion n (p.rootDatum.root j) := by
  change p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm
    (relativeWeylRootPermutation p.inclusion (QuotientGroup.mk n)
      (p.isRootDatum.relativeRootEquiv j))) = _
  rw [show ∀ β, p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm β) = β.val from
    fun β => congrArg Subtype.val (p.isRootDatum.relativeRootEquiv.apply_symm_apply β),
    relativeWeylRootPermutation_apply, relativeWeylCharacterAction_mk,
    p.isRootDatum.relativeRootEquiv_val]

/-- Two normalizer points inducing the same permutation of the roots differ by a point
centralizing the torus. -/
theorem inv_mul_mem_centralizerPoints {n n' : normalizerPoints p.inclusion}
    (h : p.normalizerRootIndexPerm n = p.normalizerRootIndexPerm n') :
    (n : rationalPoints G)⁻¹ * n' ∈ centralizerPoints p.inclusion := by
  have hinj := p.isConnectedReductive.relativeWeylRootPermutation_injective_of_isMaximalTorus
    p.inclusion p.isMaximalTorus p.isSplitTorus
  have h1 : relativeWeylRootPermutation p.inclusion (QuotientGroup.mk n) =
      relativeWeylRootPermutation p.inclusion (QuotientGroup.mk n') :=
    p.isRootDatum.relativeRootEquiv.symm.permCongrHom.injective h
  have h' := QuotientGroup.eq.mp (hinj h1)
  simpa using Subgroup.mem_subgroupOf.mp h'

theorem normalizerRootIndexPerm_pinnedWeylRepresentative (w : weylPerms p.base) :
    p.normalizerRootIndexPerm (pinnedWeylRepresentative p w) = w := by
  ext j
  apply p.rootDatum.root.injective
  rw [root_normalizerRootIndexPerm, pinnedWeylRepresentative_root]

theorem normalizerRootIndexPerm_titsNormalizerPoint (a : p.base.support) :
    p.normalizerRootIndexPerm (p.titsNormalizerPoint a) = simplePerm p.base a := by
  ext j
  apply p.rootDatum.root.injective
  rw [root_normalizerRootIndexPerm, p.weylAction_titsNormalizerPoint a, simplePerm,
    p.rootDatum.root_reflectionPerm]

theorem normalizerRootIndexPerm_list_prod (x : List p.base.support) :
    p.normalizerRootIndexPerm ((x.map p.titsNormalizerPoint).prod) = wordPerm p.base x := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod
    (List.map_congr_left (fun a _ => normalizerRootIndexPerm_titsNormalizerPoint a))

variable (p) in
/-- Every reflection permutation lies in the group generated by the simple reflections. -/
theorem reflectionPerm_mem_weylPerms (j : p.rootIndex) :
    p.rootDatum.reflectionPerm j ∈ weylPerms p.base := by
  have key : ∀ i, p.base.IsPos i → p.rootDatum.reflectionPerm i ∈ weylPerms p.base := by
    intro i hi
    refine RootPairing.Base.IsPos.induction_on_reflect
      (p := fun i => p.rootDatum.reflectionPerm i ∈ weylPerms p.base) hi
      (fun a ha => simplePerm_mem p.base ⟨a, ha⟩) ?_
    intro i a hi ha
    rw [← reflectionPerm_conj]
    exact mul_mem (mul_mem (simplePerm_mem p.base ⟨a, ha⟩) hi) (simplePerm_mem p.base ⟨a, ha⟩)
  by_cases hj : p.base.IsPos j
  · exact key j hj
  · have h := key _ ((isPos_reflectionPerm_self_iff p.base j).mpr hj)
    rw [← reflectionPerm_conj] at h
    have e : p.rootDatum.reflectionPerm j * p.rootDatum.reflectionPerm j = 1 := by
      ext k
      simp
    rwa [e, one_mul] at h

variable (p) in
theorem indexEquiv_mem_weylPerms {ω : p.rootDatum.Aut} (hω : ω ∈ p.rootDatum.weylGroup) :
    ω.indexEquiv ∈ weylPerms p.base := by
  have h : p.rootDatum.weylGroupToPerm ⟨ω, hω⟩ ∈ p.rootDatum.weylGroupToPerm.range := ⟨_, rfl⟩
  rw [RootPairing.range_weylGroupToPerm] at h
  refine (Subgroup.closure_le _).mpr ?_ h
  rintro _ ⟨j, rfl⟩
  exact p.reflectionPerm_mem_weylPerms j

variable (p) in
/-- The permutation of the roots induced by a normalizer point is a Weyl permutation. -/
theorem exists_normalizerRootIndexPerm_eq (n : normalizerPoints p.inclusion) :
    ∃ w : weylPerms p.base, p.normalizerRootIndexPerm n = w := by
  obtain ⟨ω, hω, he⟩ : weylAction p.inclusion n ∈
      Subgroup.map (RootPairing.Equiv.weightHom p.rootDatum) p.rootDatum.weylGroup := by
    rw [← (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum).1]
    exact MonoidHom.mem_range.mpr ⟨n, rfl⟩
  refine ⟨⟨ω.indexEquiv, p.indexEquiv_mem_weylPerms hω⟩, ?_⟩
  ext j
  apply p.rootDatum.root.injective
  rw [root_normalizerRootIndexPerm, ← he]
  exact ω.root_weightMap_apply p.rootDatum p.rootDatum j

/-- The image of a pinned Weyl representative under a pinned automorphism, as a product of pinned
simple lifts. -/
theorem Iso.map_pinnedWeylRepresentative (θ : p.Iso p) (w : weylPerms p.base) :
    rationalPoints.map θ.groupIso.hom (pinnedWeylRepresentative p w : rationalPoints G) =
      ((((reducedWord p.base w).map θ.simpleIndex).map p.titsNormalizerPoint).prod :
        normalizerPoints p.inclusion) := by
  let f := (normalizerPoints p.inclusion).subtype
  change rationalPoints.map θ.groupIso.hom
      (f (((reducedWord p.base w).map p.titsNormalizerPoint).prod)) =
    f ((((reducedWord p.base w).map θ.simpleIndex).map p.titsNormalizerPoint).prod)
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact θ.titsNormalizerPoint_map a

/-! ### The Bruhat decomposition with pinned Weyl representatives -/

variable (p) in
/-- Every rational point is `a ṅ_w q` with `ṅ_w` a pinned Weyl representative, `a` in the
unipotent radical of the Borel subgroup of `2ρ^∨` with `ṅ_w⁻¹ a ṅ_w` in the opposite unipotent
radical, and `q` in the Borel subgroup. -/
theorem exists_eq_mul_pinnedWeylRepresentative_mul (y : rationalPoints G) :
    ∃ (w : weylPerms p.base) (a q : rationalPoints G),
      a ∈ RationalPoint.unipotent p.positiveCorootGm ∧
      (pinnedWeylRepresentative p w : rationalPoints G)⁻¹ * a * pinnedWeylRepresentative p w ∈
        RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm) ∧
      q ∈ RationalPoint.parabolic p.positiveCorootGm ∧
      y = a * pinnedWeylRepresentative p w * q := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  obtain ⟨n, hn, p₁, hp₁, p₂, hp₂, hy⟩ := (rationalBruhat k G p.isConnectedReductive p.torus
    p.inclusion hi p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum).1 y
  obtain ⟨⟨u, l⟩, ⟨hu, hl, hp₁eq⟩, -⟩ :=
    RationalPoint.existsUnique_unipotent_mul_levi p.positiveCorootGm hp₁
  have hlC : l ∈ centralizerPoints p.inclusion := by
    rw [p.centralizerPoints_eq_range, ← p.levi_positiveCorootGm]
    exact hl
  let n₁ : normalizerPoints p.inclusion := ⟨l * n, mul_mem (centralizerPoints_le_normalizerPoints hlC) hn⟩
  obtain ⟨w, hw⟩ := p.exists_normalizerRootIndexPerm_eq n₁
  have hc := inv_mul_mem_centralizerPoints (n := pinnedWeylRepresentative p w) (n' := n₁)
    (by rw [normalizerRootIndexPerm_pinnedWeylRepresentative, hw])
  set m := (pinnedWeylRepresentative p w : rationalPoints G) with hm
  have hcP : m⁻¹ * (l * n) ∈ RationalPoint.parabolic p.positiveCorootGm := by
    apply RationalPoint.levi_le_parabolic
    rw [p.levi_positiveCorootGm, ← p.centralizerPoints_eq_range]
    exact hc
  have hZ := genericCentralizer k G p.isConnectedReductive p.torus p.inclusion hi
    p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum
  obtain ⟨a, b, hab, ha, hb⟩ := hasUnipotentWeylFactorization_of_oppositeCell p.inclusion
    p.positiveCorootSum oppositeCellStatement hZ (pinnedWeylRepresentative p w) ⟨u, hu⟩
  refine ⟨w, a, m⁻¹ * b * m * (m⁻¹ * (l * n)) * p₂, a.2, ha, ?_, ?_⟩
  · exact mul_mem (mul_mem (RationalPoint.unipotent_le_parabolic _ hb) hcP) hp₂
  · rw [hy, hp₁eq]
    change u * l * n * p₂ = _
    rw [show u = (a : rationalPoints G) * b from hab, ← hm]
    group

/-- Uniqueness of the factors `a` and `q` in `a ṅ q`. -/
theorem eq_of_mul_mul_eq {m a a' q q' : rationalPoints G}
    (ha : m⁻¹ * a * m ∈ RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm))
    (ha' : m⁻¹ * a' * m ∈ RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm))
    (hq : q ∈ RationalPoint.parabolic p.positiveCorootGm)
    (hq' : q' ∈ RationalPoint.parabolic p.positiveCorootGm)
    (h : a * m * q = a' * m * q') : a = a' ∧ q = q' := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hrel : a'⁻¹ * a = m * q' * q⁻¹ * m⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * m * q) * q⁻¹ * m⁻¹ := by group
      _ = a'⁻¹ * (a' * m * q') * q⁻¹ * m⁻¹ := by rw [h]
      _ = m * q' * q⁻¹ * m⁻¹ := by group
  have hx : (m⁻¹ * a' * m)⁻¹ * (m⁻¹ * a * m) = q' * q⁻¹ := by
    rw [show (m⁻¹ * a' * m)⁻¹ * (m⁻¹ * a * m) = m⁻¹ * (a'⁻¹ * a) * m by group, hrel]
    group
  have hxV := mul_mem (inv_mem ha') ha
  have hxP : q' * q⁻¹ ∈ RationalPoint.parabolic p.positiveCorootGm := mul_mem hq' (inv_mem hq)
  rw [hx] at hxV
  have hx1 : q' * q⁻¹ ∈ (⊥ : SubgroupFunctor G).carrier (Over.mk (𝟙 _)) := by
    rw [← Dynamic.opposite_unipotent_inf_parabolic p.positiveCorootGm]
    exact ⟨hxV, hxP⟩
  have hqq : q' = q := mul_inv_eq_one.mp (Subgroup.mem_bot.mp hx1)
  subst hqq
  refine ⟨?_, rfl⟩
  have := mul_right_cancel h
  exact mul_right_cancel this

/-! ### Bruhat factors of a point fixed modulo the centre -/

/-- Over an infinite field, a rational point commuting with every rational point centralizes the
pinned torus. -/
theorem mem_centralizerPoints_of_commute [Infinite k] {z : rationalPoints G}
    (hz : ∀ g : rationalPoints G, Commute z g) : z ∈ centralizerPoints p.inclusion := by
  rw [(normalizerPointsInfiniteField k G p.isConnectedReductive p.torus p.inclusion
    (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus).1).2]
  exact Subgroup.mem_centralizer_iff.mpr fun h _ => (hz h).symm.eq

/-- A rational point centralizing the pinned torus is a rational Levi point of `2ρ^∨`. -/
theorem mem_levi_of_mem_centralizerPoints {z : rationalPoints G}
    (hz : z ∈ centralizerPoints p.inclusion) : z ∈ RationalPoint.levi p.positiveCorootGm := by
  rw [p.levi_positiveCorootGm, ← p.centralizerPoints_eq_range]
  exact hz

/-- Let `y = a ṅ_w q` be a factorization as in `exists_eq_mul_pinnedWeylRepresentative_mul`, and
`θ` a pinned automorphism such that `y⁻¹ θ(y)` is central. Over an infinite field, `θ` fixes `a`
and `ṅ_w`, and `θ(q) = q · y⁻¹ θ(y)`. -/
theorem Iso.map_eq_of_eq_mul_pinnedWeylRepresentative_mul [Infinite k] (θ : p.Iso p)
    {w : weylPerms p.base} {a q y : rationalPoints G}
    (ha : a ∈ RationalPoint.unipotent p.positiveCorootGm)
    (ha' : (pinnedWeylRepresentative p w : rationalPoints G)⁻¹ * a * pinnedWeylRepresentative p w ∈
      RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm))
    (hq : q ∈ RationalPoint.parabolic p.positiveCorootGm)
    (hy : y = a * pinnedWeylRepresentative p w * q)
    (hz : ∀ g : rationalPoints G, Commute (y⁻¹ * rationalPoints.map θ.groupIso.hom y) g) :
    rationalPoints.map θ.groupIso.hom a = a ∧
      rationalPoints.map θ.groupIso.hom (pinnedWeylRepresentative p w : rationalPoints G) =
        pinnedWeylRepresentative p w ∧
      rationalPoints.map θ.groupIso.hom q = q * (y⁻¹ * rationalPoints.map θ.groupIso.hom y) := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have hzC : y⁻¹ * rationalPoints.map θ.groupIso.hom y ∈ centralizerPoints p.inclusion :=
    mem_centralizerPoints_of_commute hz
  have hzP : y⁻¹ * rationalPoints.map θ.groupIso.hom y ∈
      RationalPoint.parabolic p.positiveCorootGm :=
    RationalPoint.levi_le_parabolic _ (mem_levi_of_mem_centralizerPoints hzC)
  set f := rationalPoints.map θ.groupIso.hom with hf
  set z := y⁻¹ * f y with hzdef
  set m := (pinnedWeylRepresentative p w : rationalPoints G) with hm
  have hχ := θ.positiveCorootGm_comp
  have hfa : f a ∈ RationalPoint.unipotent p.positiveCorootGm :=
    map_mem_unipotent_of_comp θ.groupIso hχ ha
  have hfq : f q ∈ RationalPoint.parabolic p.positiveCorootGm :=
    map_mem_parabolic_of_comp θ.groupIso hχ hq
  have hfy : f y = a * m * (q * z) := by
    rw [show a * m * (q * z) = a * m * q * z by group, ← hy, hzdef, mul_inv_cancel_left]
  have hfy' : f y = f a * f m * f q := by rw [hy, map_mul, map_mul]
  set N' : normalizerPoints p.inclusion :=
    (((reducedWord p.base w).map θ.simpleIndex).map p.titsNormalizerPoint).prod with hN'
  have hfm : f m = (N' : rationalPoints G) := θ.map_pinnedWeylRepresentative w
  have hcell : (N' : rationalPoints G) = ((f a)⁻¹ * a) * m * (q * z * (f q)⁻¹) := by
    rw [← hfm]
    calc f m = (f a)⁻¹ * (f a * f m * f q) * (f q)⁻¹ := by group
      _ = (f a)⁻¹ * (a * m * (q * z)) * (f q)⁻¹ := by rw [← hfy', hfy]
      _ = _ := by group
  have hmk := ((rationalBruhat k G p.isConnectedReductive p.torus p.inclusion hi
    p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum).2
    (pinnedWeylRepresentative p w) N').mp
    ⟨(f a)⁻¹ * a, mul_mem (inv_mem (RationalPoint.unipotent_le_parabolic _ hfa))
        (RationalPoint.unipotent_le_parabolic _ ha),
      q * z * (f q)⁻¹, mul_mem (mul_mem hq hzP) (inv_mem hfq), hcell⟩
  have hperm : p.normalizerRootIndexPerm (pinnedWeylRepresentative p w) =
      p.normalizerRootIndexPerm N' :=
    congrArg (p.isRootDatum.relativeRootEquiv.symm.permCongrHom.toMonoidHom.comp
      (relativeWeylRootPermutation p.inclusion)) hmk
  rw [normalizerRootIndexPerm_pinnedWeylRepresentative, hN', normalizerRootIndexPerm_list_prod,
    θ.wordPerm_map_simpleIndex, wordPerm_reducedWord] at hperm
  have hfm' : f m = m := θ.pinnedWeylRepresentative_map w hperm.symm
  have hfa' : m⁻¹ * f a * m ∈
      RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm) := by
    have h : f (m⁻¹ * a * m) ∈
        RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm) :=
      map_mem_unipotent_of_comp θ.groupIso (oppositeCocharacter_comp θ.groupIso hχ) ha'
    rwa [map_mul, map_mul, map_inv, hfm'] at h
  rw [hfm'] at hfy'
  have key := eq_of_mul_mul_eq hfa' ha' hfq (mul_mem hq hzP) (hfy'.symm.trans hfy)
  exact ⟨key.1, hfm', key.2⟩

variable (p) in
/-- **Factorization of a point fixed modulo the centre.** Over an infinite field, let `A` be a set
of pinned automorphisms and `y` a rational point with `y⁻¹ θ(y)` central for every `θ ∈ A`. Then
`y = x · t · u` with `t` a rational point of the pinned torus, `x` and `u` fixed by every `θ ∈ A`,
and `t⁻¹ θ(t)` central for every `θ ∈ A`. -/
theorem exists_fixed_mul_torusPoint_mul [Infinite k] (A : Set (p.Iso p)) (y : rationalPoints G)
    (hy : ∀ θ ∈ A, ∀ g : rationalPoints G,
      Commute (y⁻¹ * rationalPoints.map θ.groupIso.hom y) g) :
    ∃ (x : rationalPoints G) (t : rationalPoints p.torus.toGrp) (u : rationalPoints G),
      y = x * rationalPoints.map p.inclusion t * u ∧
      ∀ θ ∈ A, rationalPoints.map θ.groupIso.hom x = x ∧
        rationalPoints.map θ.groupIso.hom u = u ∧
        ∀ g : rationalPoints G, Commute ((rationalPoints.map p.inclusion t)⁻¹ *
          rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion t)) g := by
  obtain ⟨w, a, q, ha, ha', hq, hyq⟩ := p.exists_eq_mul_pinnedWeylRepresentative_mul y
  obtain ⟨⟨l, u⟩, ⟨hl, hu, hq_eq⟩, -⟩ :=
    RationalPoint.existsUnique_levi_mul_unipotent p.positiveCorootGm hq
  have hl' : l ∈ RationalPoint.levi p.positiveCorootGm := hl
  have hu' : u ∈ RationalPoint.unipotent p.positiveCorootGm := hu
  have hq' : q = l * u := hq_eq
  have hlT : l ∈ (SubgroupFunctor.range p.inclusion).carrier (Over.mk (𝟙 _)) := by
    rw [← p.levi_positiveCorootGm]
    exact hl'
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hlT
  have hlt : rationalPoints.map p.inclusion t = l := ht
  refine ⟨a * pinnedWeylRepresentative p w, t, u, ?_, ?_⟩
  · rw [hyq, hq', hlt]
    exact (mul_assoc _ _ _).symm
  · intro θ hθ
    obtain ⟨h1, h2, h3⟩ :=
      θ.map_eq_of_eq_mul_pinnedWeylRepresentative_mul ha ha' hq hyq (hy θ hθ)
    have hzc := hy θ hθ
    set z := y⁻¹ * rationalPoints.map θ.groupIso.hom y with hz
    have hzL : z ∈ RationalPoint.levi p.positiveCorootGm :=
      mem_levi_of_mem_centralizerPoints (mem_centralizerPoints_of_commute hzc)
    have hχ := θ.positiveCorootGm_comp
    have hfl : rationalPoints.map θ.groupIso.hom l ∈ RationalPoint.levi p.positiveCorootGm :=
      map_mem_levi_of_comp θ.groupIso hχ hl'
    have hfu : rationalPoints.map θ.groupIso.hom u ∈ RationalPoint.unipotent p.positiveCorootGm :=
      map_mem_unipotent_of_comp θ.groupIso hχ hu'
    have hqz : q * z ∈ RationalPoint.parabolic p.positiveCorootGm :=
      mul_mem hq (RationalPoint.levi_le_parabolic _ hzL)
    have e₁ : q * z = rationalPoints.map θ.groupIso.hom l * rationalPoints.map θ.groupIso.hom u := by
      rw [← h3, hq', map_mul]
    have e₂ : q * z = l * z * u := by
      rw [hq']
      calc l * u * z = l * (z * u) := by rw [mul_assoc, (hzc u).eq]
        _ = l * z * u := (mul_assoc _ _ _).symm
    have e := (RationalPoint.existsUnique_levi_mul_unipotent p.positiveCorootGm hqz).unique
      (y₁ := (rationalPoints.map θ.groupIso.hom l, rationalPoints.map θ.groupIso.hom u))
      (y₂ := (l * z, u)) ⟨hfl, hfu, e₁⟩ ⟨mul_mem hl' hzL, hu', e₂⟩
    obtain ⟨el, eu⟩ := Prod.mk.inj e
    refine ⟨?_, eu, ?_⟩
    · rw [map_mul, h1, h2]
    · intro g
      rw [hlt]
      change Commute (l⁻¹ * rationalPoints.map θ.groupIso.hom l) g
      rw [el, inv_mul_cancel_left]
      exact hzc g

end SplitPinning

end Langlands.GroupScheme
