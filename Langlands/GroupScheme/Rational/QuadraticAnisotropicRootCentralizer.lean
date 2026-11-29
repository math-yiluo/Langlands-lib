import Langlands.GroupScheme.Rational.QuadraticAnisotropicTorusLattices
import Langlands.GroupScheme.Rational.DynamicCocharacterTower
import Langlands.GroupScheme.Dynamic.SignedParabolicComparison
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Rational.RootOrthogonalCentralizer
import Langlands.GroupScheme.Rational.TorusCentralizerImage
import Langlands.GroupScheme.Reductive.RootReducednessProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Dynamic.CentralizerRootsProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Rational.DerivedTorusCentralComplement
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots
import Langlands.GroupScheme.Reductive.TitsKernelTorus
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.RelativeDiagonalizableSplit
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # The descended centralizer of an opposite root pair

An integral cocharacter can be chosen so that exactly the two opposite roots
vanish on it. The quadratic descent fixes its centralizer. The derived group
of the descended centralizer is simply connected.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.QuadraticAnisotropicToralKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Descent

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
  [FiniteDimensional F L] [IsGalois F L]

local notation "b" => algebraBaseMap F L
local notation "T_L" => Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_L" => Functor.obj (GroupScheme.baseChange b) G
local notation "i_L" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

/-- The dynamic centralizer of a cocharacter of the split torus is fixed
by coefficient transport, since opposite cocharacters have equal centralizers. -/
theorem galoisTransport_cocharacter_centralizer (hL : Module.finrank F L = 2)
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp) (hTL : IsSplitTorus (T_L).toGrp)
    (ν : cocharacterLattice T_L) (σ : L ≃ₐ[F] L) :
    SubgroupFunctor.galoisTransport F L G σ
        (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i_L)) =
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i_L) := by
  rw [← centralizer_galoisRepresentation i σ ν]
  by_cases hσ : σ = 1
  · rw [hσ, map_one]
    rfl
  · rw [cocharacter_galois_eq_neg T hL hT hTa hTL hσ, Dynamic.centralizer_groupHom_neg]

/-- The dynamic centralizer of any cocharacter of the split torus has
an affine closed model over the ground field. -/
theorem exists_descent_cocharacter_centralizer [IsAffineHom G.X.hom]
    (hL : Module.finrank F L = 2) (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    (hTL : IsSplitTorus (T_L).toGrp) (ν : cocharacterLattice T_L) :
    ∃ (M : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G),
      IsAffine M.X.left ∧ IsClosedSubgroup m ∧
        (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i_L)).IsRepresentedBy
          ((GroupScheme.baseChange b).map m) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine (G_L).X.left := by
    change IsAffine (Limits.pullback G.X.hom b)
    infer_instance
  let νG := CommGroupScheme.groupHom ν ≫ i_L
  let j := Dynamic.Affine.centralizerHom νG
  have hj := Dynamic.Affine.isClosedSubgroup_centralizerHom νG
  have hrep := Dynamic.Affine.isRepresentedBy_centralizerHom νG
  obtain ⟨M, m, e, hM, hm, he⟩ := Descent.GaloisInvariantClosedSubgroup.exists_descent hj
    (fun σ => by
      rw [radicalGaloisHom, ← SubgroupFunctor.descentTransport_range, hrep.2]
      exact galoisTransport_cocharacter_centralizer i hL hT hTa hTL ν σ)
  let : IsClosedImmersion ((GroupScheme.baseChange b).map m).hom.hom.left := hm.baseChange b
  refine ⟨M, m, hM, hm, Over.mono_of_mono_left _, ?_⟩
  rw [he, SubgroupFunctor.range_iso_comp, hrep.2]

end Descent

section Split

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
  {J : Type v} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}

/-- A cocharacter orthogonal to a chosen root can avoid all the other root
hyperplanes except that of its opposite root. -/
theorem exists_cocharacter_roots_eq_pair (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) (hP : IsRootDatumOf i P) (j : J) :
    ∃ ν : cocharacterLattice T,
      {β | β ∈ roots i ∧ latticePairing T β ν = 0} = {P.root j, -P.root j} := by
  let : Smooth G.X.hom := hG.smooth
  have hpair : latticePairing T (P.root j) (P.coroot j) = 2 := by
    rw [← hP.1, P.root_coroot_two]
  obtain ⟨ν, hν, horth⟩ := hT.exists_rootOrthogonalCocharacter i (P.root j) (P.coroot j)
  have hroot : P.root j ∈ roots i := hP.2.1 ▸ Set.mem_range_self j
  have hneg : -P.root j ∈ roots i := hP.2.1 ▸ P.neg_mem_range_root_iff.mpr (Set.mem_range_self j)
  refine ⟨ν, Set.ext fun β => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hβ, hβν⟩
    have hdep : ¬ LinearIndependent ℤ ![β, P.root j] := by
      intro hlin
      have h := (hlin.eq_zero_of_pair' (horth β hβ hβν)).1
      rw [hpair] at h
      norm_num at h
    exact rootReducedness k G hG T hT i hi β hβ (P.root j) hroot hdep
  · rintro (rfl | rfl)
    · exact ⟨hroot, hν⟩
    · exact ⟨hneg, by rw [map_neg, LinearMap.neg_apply, hν, neg_zero]⟩

/-- A coroot belonging to a reductive subgroup with the same split maximal torus
factors, inside that subgroup, through its derived group. -/
theorem exists_coroot_factor_of_mem_subgroup_roots
    [LocallyOfFiniteType G.X.hom]
    (hT : IsSplitTorus T.toGrp) (hi : IsClosedSubgroup i)
    (hP : IsRootDatumOf i P) (j : J)
    {M D : GroupScheme (Spec (CommRingCat.of k))} (m : M ⟶ G) (d : D ⟶ M)
    (hM : IsConnectedReductive M) (hd : IsDerivedSubgroup d)
    (t : T.toGrp ⟶ M) (ht : t ≫ m = i) (htmax : IsMaximalTorus t)
    (hj : haveI := hM.isAffineHom; P.root j ∈ roots t) :
    ∃ v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ D,
      v ≫ d = CommGroupScheme.groupHom (P.coroot j) ≫ t := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : IsClosedImmersion i.hom.hom.left := hi
  let : IsClosedImmersion t.hom.hom.left := htmax.2.1
  let : Finite (weylImage i) := splitTorusWeylImageFinite k G T hT i hi
  obtain ⟨K, _, R, hR, _⟩ := rootDatumExistenceIndependent k M hM T hT t htmax
  rw [← hR.2.1] at hj
  obtain ⟨r, hr⟩ := hj
  have hcoroot := hP.coroot_eq_of_comp_of_finite_weylImage i t m ht hR hr.symm
  have hν : SubgroupFunctor.range (CommGroupScheme.groupHom (P.coroot j) ≫ t) ≤
      SubgroupFunctor.range d := by
    rw [hcoroot]
    have h := hR.coroot_mem_cocharactersLandingIn t hd.1 hd.containsCommutators r
    intro U x hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact h U z
  rw [hd.2] at hν
  exact ⟨hd.isRepresentedBy.factorHom _ hν, hd.isRepresentedBy.factorHom_comp _ hν⟩

end Split

section Derived

variable {k : Type u} [Field k]
  {M D : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- If the roots on a split maximal torus are an opposite pair, their
restrictions give an opposite pair on a split maximal torus of the derived group. -/
theorem exists_splitMaximalTorus_roots_eq_pair_derived (hM : IsConnectedReductive M)
    (d : D ⟶ M) (hd : IsDerivedSubgroup d) (t : T.toGrp ⟶ M)
    (ht : IsMaximalTorus t) (hT : IsSplitTorus T.toGrp) (α : characterLattice T)
    (hroots : haveI := hM.isAffineHom; roots t = {α, -α}) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of k))) (j : U.toGrp ⟶ D)
      (β : characterLattice U), IsMaximalTorus j ∧ IsSplitTorus U.toGrp ∧
      haveI := (hd.isConnectedReductive hM).isAffineHom
      roots j = {β, -β} := by
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : Smooth M.X.hom := hM.smooth
  let : IsAffineHom D.X.hom := (hd.isConnectedReductive hM).isAffineHom
  let : Smooth D.X.hom := (hd.isConnectedReductive hM).smooth
  let : Mono d.hom.hom := hd.isRepresentedBy.1
  let U := commutativeSubgroupIntersection t d
  let j : U.toGrp ⟶ D := commutativeSubgroupIntersectionSnd t d
  let e : U ⟶ T := Additive.ofMul (commutativeSubgroupIntersectionFst t d)
  have hj : IsMaximalTorus j :=
    isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hM d hd t ht
  have hU : IsSplitTorus U.toGrp := by
    classical
    obtain ⟨Λ, hΛ, _, ⟨f⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus
      hT (commutativeSubgroupIntersectionFst t d)
      (isClosedSubgroup_commutativeSubgroupIntersectionFst t d hd.1)
    let : AddCommGroup Λ := hΛ
    obtain ⟨K, hK, aK, hUK⟩ := hj.1
    let : Field K := hK
    let : Algebra k K := aK
    let q := algebraBaseMap k K
    let fK : (GroupScheme.baseChange q).obj U.toGrp ≅
        (Diagonalizable.groupScheme (CommRingCat.of K) Λ).toGrp :=
      (GroupScheme.baseChange q).mapIso f ≪≫ Diagonalizable.baseChangeIso q Λ
    obtain ⟨I, hI, ⟨g⟩⟩ := IsSplitTorus.of_iso fK.symm hUK
    let : Fintype I := Fintype.ofFinite I
    exact ⟨I, hI, ⟨f ≪≫ Diagonalizable.splitIso _
      (Diagonalizable.characterEquivOfSplitIso K g)⟩⟩
  have hsquare : j ≫ d = CommGroupScheme.groupHom e ≫ t :=
    (commutativeSubgroupIntersection_condition t d).symm
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistenceIndependent k M hM T hT t ht
  let C := derivedTorusCentralComplement e j t d hM hd
    (ht.isMaximalSplitTorus hT) (hj.isMaximalSplitTorus hU) hsquare hP
  let : Flat (RelativeRoot.centralComplementProduct e C.map).hom.hom.left := C.flat
  let : Surjective (RelativeRoot.centralComplementProduct e C.map).hom.hom.left := C.surjective
  let E := RelativeRoot.derivedRelativeRootEquiv e C.map j t d hd hsquare hU hT
    C.isSplit C.isCentral
  refine ⟨U, j, e ≫ α, hj, hU, ?_⟩
  change relativeRoots j = {e ≫ α, -(e ≫ α)}
  ext γ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hγ
    obtain ⟨δ, hδ⟩ := E.surjective ⟨γ, hγ⟩
    have he : e ≫ δ.val = γ := congrArg Subtype.val hδ
    have hm := δ.property
    change δ.val ∈ roots t at hm
    rw [hroots, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm
    · exact Or.inl (he.symm.trans (congrArg (e ≫ ·) hm))
    · right
      rw [← he, hm, Preadditive.comp_neg]
  · rintro (rfl | rfl)
    · exact (E ⟨α, by change α ∈ roots t; rw [hroots]; simp⟩).property
    · rw [← Preadditive.comp_neg]
      exact (E ⟨-α, by change -α ∈ roots t; rw [hroots]; simp⟩).property

end Derived

section Quadratic

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap F L
local notation "B" => GroupScheme.baseChange b
local notation "T_L" => Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_L" => Functor.obj B G
local notation "i_L" => CategoryTheory.Functor.map B i

local instance : IsAffineHom (G_L).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

/-- Descend the centralizer of a cocharacter that cuts out the opposite
root pair. Its derived subgroup is simply connected, and the lifted maximal
torus in the centralizer over the splitting field has precisely the two roots. -/
theorem exists_rootCentralizer_derived (hG : IsSimplyConnected G)
    (hL : Module.finrank F L = 2) (hi : IsMaximalTorus i)
    (hTL : IsSplitTorus (T_L).toGrp) (hTa : IsAnisotropic T.toGrp)
    {J : Type v} {P : RootDatum J (characterLattice T_L) (cocharacterLattice T_L)}
    (hP : IsRootDatumOf (T := T_L) i_L P) (j : J) :
    ∃ (M : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G)
      (D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ M),
      IsClosedSubgroup m ∧ IsDerivedSubgroup d ∧ IsSimplyConnected D ∧
      ∃ (hML : IsConnectedReductive ((B).obj M)) (t : (T_L).toGrp ⟶ (B).obj M),
        t ≫ (B).map m = i_L ∧ IsMaximalTorus t ∧
        haveI := hML.isAffineHom
        roots t = {P.root j, -P.root j} := by
  let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
  have hGL := isSimplyConnectedFieldExtension F L G hG
  have hGLred := hGL.isSemisimple.isConnectedReductive
  have hiL : IsMaximalTorus (T := T_L) i_L :=
    (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
  obtain ⟨ν, hν⟩ := exists_cocharacter_roots_eq_pair
    (T := T_L) (G := G_L) (P := P) i_L hGLred hTL hiL hP j
  obtain ⟨M, m, _, hm, hrep⟩ :=
    exists_descent_cocharacter_centralizer i hL hi.1 hTa hTL ν
  let χ := CommGroupScheme.groupHom ν ≫ i_L
  have hmL : IsClosedSubgroup ((B).map m) := hm.baseChange b
  have hML : IsConnectedReductive ((B).obj M) :=
    dynamicCentralizerReductive L G_L hGLred χ ((B).obj M) ((B).map m) hmL hrep
  let : IsAffineHom ((B).obj M).X.hom := hML.isAffineHom
  let : IsAffineHom M.X.hom := hm.isAffineHom_source
  let : LocallyOfFiniteType M.X.hom := hm.locallyOfFiniteType
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F M
  have hdL : IsDerivedSubgroup ((B).map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  have hDL : IsSimplyConnected ((B).obj D) := by
    let A := isSplitTorus_gm.dominantFactorization χ
    have hArep : (torusCentralizer A.inclusion).IsRepresentedBy ((B).map m) := by
      rw [← dynamicCentralizer_eq_torusCentralizer_image χ A]
      exact hrep
    exact splitTorusCentralizerDerivedSimplyConnected L G_L hGL _ A.inclusion
      A.isSplitSubtorus ((B).obj M) ((B).map m) hArep ((B).obj D) ((B).map d) hdL
  have hD : IsSimplyConnected D := (isSimplyConnected_fieldExtension_iff (K := L) D).mp hDL
  have hle : SubgroupFunctor.range i_L ≤ Dynamic.centralizer χ :=
    range_le_centralizer_groupHom_comp (T := T_L) (G := G_L) i_L ν
  let t : (T_L).toGrp ⟶ (B).obj M := hrep.factorHom i_L hle
  have ht : t ≫ (B).map m = i_L := hrep.factorHom_comp i_L hle
  have htmax : IsMaximalTorus (T := T_L) t := by
    apply IsMaximalTorus.of_comp hmL
    rw [ht]
    exact hiL
  refine ⟨M, m, D, d, hm, hd, hD, hML, t, ht, htmax, ?_⟩
  exact (dynamicCentralizerRoots L G_L hGLred T_L hTL i_L hiL ν ((B).obj M)
    ((B).map m) hmL hrep hML t ht).trans hν

omit [FiniteDimensional F L] [IsGalois F L] in
/-- A coroot component that descends to the ground field factors through the
derived subgroup of the descended centralizer. -/
theorem exists_factor_coroot_component [LocallyOfFiniteType G.X.hom]
    (hi : IsMaximalTorus i) (hG : IsSimplyConnected G) (hTL : IsSplitTorus (T_L).toGrp)
    {J : Type v} {P : RootDatum J (characterLattice T_L) (cocharacterLattice T_L)}
    (hP : IsRootDatumOf (T := T_L) i_L P) (j : J)
    (α : characterLattice T_L) (π : T ⟶ T)
    (hπ : (CommGroupScheme.baseChange b).map π = α ≫ P.coroot j)
    {M D : GroupScheme (Spec (CommRingCat.of F))} (m : M ⟶ G) (d : D ⟶ M)
    (hm : IsClosedSubgroup m) (hd : IsDerivedSubgroup d)
    (hML : IsConnectedReductive ((B).obj M)) (t : (T_L).toGrp ⟶ (B).obj M)
    (ht : t ≫ (B).map m = i_L) (htmax : IsMaximalTorus t)
    (hj : haveI := hML.isAffineHom; P.root j ∈ roots t) :
    ∃ s : T.toGrp ⟶ D, s ≫ (d ≫ m) = CommGroupScheme.groupHom π ≫ i := by
  let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
  let : IsAffineHom M.X.hom := hm.isAffineHom_source
  let : LocallyOfFiniteType M.X.hom := hm.locallyOfFiniteType
  let : LocallyOfFiniteType (G_L).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
  have hiL : IsMaximalTorus (T := T_L) i_L :=
    (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
  have hdL : IsDerivedSubgroup ((B).map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  obtain ⟨v, hv⟩ := exists_coroot_factor_of_mem_subgroup_roots
    (T := T_L) (P := P) i_L hTL hiL.2.1 hP j ((B).map m) ((B).map d)
    hML hdL t ht htmax hj
  let f := CommGroupScheme.groupHom π ≫ i
  let g := d ≫ m
  let sL : (T_L).toGrp ⟶ (B).obj D := CommGroupScheme.groupHom α ≫ v
  have hv' := congrArg (fun a => a ≫ (B).map m) hv
  simp only [Category.assoc] at hv'
  have hc : (B).map f = sL ≫ (B).map g := by
    rw [Functor.map_comp, Functor.map_comp]
    change CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map π) ≫ i_L =
      sL ≫ ((B).map d ≫ (B).map m)
    rw [hπ]
    change (CommGroupScheme.groupHom α ≫ CommGroupScheme.groupHom (P.coroot j)) ≫ i_L =
      (CommGroupScheme.groupHom α ≫ v) ≫ ((B).map d ≫ (B).map m)
    simp only [Category.assoc, ← ht, hv']
  let : Surjective b := (fieldExtension_fpqc F L).1
  let : Flat b := (fieldExtension_fpqc F L).2.1
  let : QuasiCompact b := (fieldExtension_fpqc F L).2.2
  let : IsClosedImmersion g.hom.hom.left := hd.1.comp hm
  let : Mono g.hom.hom := Over.mono_of_mono_left _
  have hle : SubgroupFunctor.range f ≤ SubgroupFunctor.range g := by
    apply SubgroupFunctor.le_range_of_baseChange_le b g
    rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom, hc]
    exact SubgroupFunctor.range_comp_le sL ((B).map g)
  let hrep : (SubgroupFunctor.range g).IsRepresentedBy g := ⟨inferInstance, rfl⟩
  exact ⟨hrep.factorHom f hle, hrep.factorHom_comp f hle⟩

end Quadratic

end Langlands.GroupScheme.QuadraticAnisotropicToralKernel
