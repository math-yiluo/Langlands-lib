import Langlands.GroupScheme.Rational.TypeE6ComplementaryLeviPinning
import Langlands.GroupScheme.Rational.DominantWeightTriangularity
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.Rational.RootSubgroupConjugation
import Langlands.GroupScheme.Rational.ParabolicRootPresentationCentralFactor
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Derived.EpiProductDetection
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedGeometricReduction
import Langlands.GroupScheme.Reductive.ProductTorusRootSubgroup
import Langlands.GroupScheme.Reductive.RootSubgroupCommutationGeneration
import Langlands.LinearAlgebra.CartanE6LongArmFaceMultiples

/-! # The derived E₆ Levi and its complementary A₂ subgroup over a split pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.CartanE6Root Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type u} [Field k] {G M D C A : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
/-- If `eta` pairs nonnegatively with the simple roots and `x` vanishes on the simple roots on
which `eta` vanishes, then `x` vanishes on every root on which `eta` vanishes. -/
private theorem root_pairing_zero_of_simple_zero
    (p : SplitPinning G) (eta x : cocharacterLattice p.torus)
    (heta : ∀ i ∈ p.base.support, 0 ≤ p.rootDatum.root' i eta)
    (hx : ∀ i ∈ p.base.support, p.rootDatum.root' i eta = 0 → p.rootDatum.root' i x = 0)
    {r : p.rootIndex} (hr : p.rootDatum.root' r eta = 0) : p.rootDatum.root' r x = 0 := by
  let P := p.rootDatum
  let f := P.toLinearMap.flip eta
  let g := P.toLinearMap.flip x
  have hspan := coroot_span_zero_eq_span_simple P.flip p.base.flip f heta
  have hrmem : P.root r ∈ Submodule.span ℤ
      (P.flip.coroot '' {i | i ∈ p.base.flip.support ∧ f (P.flip.coroot i) = 0}) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  have hker : Submodule.span ℤ
      (P.flip.coroot '' {i | i ∈ p.base.flip.support ∧ f (P.flip.coroot i) = 0}) ≤
        LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hx i hi.1 hi.2
  exact hker hrmem

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
/-- In a simply connected group, a cocharacter of the pinned torus is determined by its
pairings with the simple roots. -/
private theorem cocharacter_eq_of_simple_pairings'
    (p : SplitPinning G) (hG : IsSimplyConnected G)
    {ν ζ : cocharacterLattice p.torus}
    (h : ∀ a : p.base.support, p.rootDatum.root' a.val ν = p.rootDatum.root' a.val ζ) :
    ν = ζ := by
  let : Fintype p.rootIndex := Fintype.ofFinite _
  have hspan := splitSimplyConnectedCorootSpan k G hG p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  have hfin : Finite (cocharacterLattice p.torus ⧸ p.rootDatum.flip.rootSpan ℤ) := by
    change Finite (cocharacterLattice p.torus ⧸ p.rootDatum.corootSpan ℤ)
    rw [hspan]
    infer_instance
  apply sub_eq_zero.mp
  apply Langlands.RootDatum.Triangular.eq_zero_of_forall_simple_coroot
    (P := p.rootDatum.flip) (b := p.base.flip) hfin
  intro a ha
  change p.rootDatum.root' a (ν - ζ) = 0
  rw [map_sub, h ⟨a, ha⟩, sub_self]

omit [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
/-- The dynamic centralizer of `eta` centralizes the image of a split torus mapping to the
pinned torus, when every root on which `eta` vanishes also vanishes on the image of every
cocharacter of that split torus. -/
private theorem dynamicCentralizer_le_torusCentralizer_of_pairings
    (p : SplitPinning G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (hT : IsSplitTorus T.toGrp) (f : T ⟶ p.torus) (eta : cocharacterLattice p.torus)
    (hz : ∀ r : p.rootIndex, p.rootDatum.root' r eta = 0 →
      ∀ x : cocharacterLattice T, p.rootDatum.root' r (x ≫ f) = 0) :
    Dynamic.centralizer (CommGroupScheme.groupHom eta ≫ p.inclusion) ≤
      torusCentralizer (CommGroupScheme.groupHom f ≫ p.inclusion) := by
  let t := CommGroupScheme.groupHom f ≫ p.inclusion
  let x := centralizingCocharacter hT t
  have ht : Dynamic.centralizer (CommGroupScheme.groupHom (x ≫ f) ≫ p.inclusion) =
      torusCentralizer t := by
    change Dynamic.centralizer ((CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom f) ≫
      p.inclusion) = _
    rw [Category.assoc]
    exact centralizingCocharacter_spec hT t
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  rw [← ht]
  apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected p.isSplitTorus p.inclusion eta
    (x ≫ f)
  intro α hα hzero
  rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hα
  obtain ⟨r, rfl⟩ := hα
  rw [← p.isRootDatum.1] at hzero ⊢
  exact hz r hzero x

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] [IsAffineHom D.X.hom]
  [LocallyOfFiniteType D.X.hom] [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] in
/-- A cocharacter pushed forward along a torus map whose image factors through `κ` lands in
every subgroup functor containing the range of `κ`. -/
private theorem comp_mem_cocharactersLandingIn
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} {H : GroupScheme (Spec (CommRingCat.of k))}
    (iota : T.toGrp ⟶ G) (g : T' ⟶ T) (σ : T'.toGrp ⟶ H) (κ : H ⟶ G)
    (hsq : CommGroupScheme.groupHom g ≫ iota = σ ≫ κ) (F : SubgroupFunctor G)
    (hF : SubgroupFunctor.range κ ≤ F) (x : cocharacterLattice T') :
    x ≫ g ∈ cocharactersLandingIn iota F := by
  intro U z
  apply hF
  refine SubgroupFunctor.mem_range.mpr ⟨z ≫ (CommGroupScheme.groupHom x ≫ σ).hom.hom, ?_⟩
  have h : CommGroupScheme.groupHom (x ≫ g) ≫ iota = (CommGroupScheme.groupHom x ≫ σ) ≫ κ := by
    rw [Category.assoc, ← hsq]
    rfl
  rw [h]
  simp only [Grp.comp_hom_hom, Category.assoc]

section Complement

variable (p : SplitPinning G) (e : p.base.support ≃ Fin 6)
  (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (e a) (e b))
  (hsc : IsSimplyConnected G) (ν : cocharacterLattice p.torus) (m : ℤ) (hm : 0 < m)
  (hν : ∀ a : p.base.support,
    p.rootDatum.root' a.val ν = if e a ∈ shortArmAndCenter then m else 0)
  (j : M ⟶ G) (i : D ⟶ M)
  (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j)
  (hi : IsDerivedSubgroup i) (R : StandardLeviDerivedPinning p ν j i)
  (c : C ⟶ G) (l : A ⟶ C) (Q : TypeE6ComplementaryLeviPinning p e c l)

include hν hm in
omit [LocallyOfFiniteType G.X.hom] [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
  [LocallyOfFiniteType A.X.hom] in
/-- Every root of `G` on which `ν` vanishes vanishes on the image of every cocharacter of the
complementary torus. -/
private theorem root'_complementary_eq_zero (x : cocharacterLattice Q.pinning.torus)
    {r : p.rootIndex} (hr : p.rootDatum.root' r ν = 0) :
    p.rootDatum.root' r (x ≫ Q.torusMap) = 0 := by
  classical
  let P := p.rootDatum
  have hnν (a : p.base.support) : 0 ≤ P.root' a.val ν := by
    rw [hν]
    split <;> omega
  apply root_pairing_zero_of_simple_zero p ν _ (fun a ha => hnν ⟨a, ha⟩) _ hr
  intro a ha hzero
  have hnot : e ⟨a, ha⟩ ∉ shortArmAndCenter := by
    intro hmem
    have h := hν ⟨a, ha⟩
    rw [ite_eq_left hmem] at h
    exact hm.ne' (h.symm.trans hzero)
  let g := (P.root' a).comp (RealTorusSpace.cocharacterMapInt Q.torusMap)
  have hg : g = 0 := by
    apply LinearMap.ext_on Q.span_eq
    intro y hy
    rcases hy with rfl | rfl
    · change P.root' a (Q.shortArmCoweight ≫ Q.torusMap) = 0
      rw [Q.shortArm_pairing ⟨a, ha⟩, ite_eq_right]
      intro h1
      exact hnot (h1 ▸ by decide)
    · change P.root' a (Q.centerCoweight ≫ Q.torusMap) = 0
      rw [Q.center_pairing ⟨a, ha⟩, ite_eq_right]
      intro h3
      exact hnot (h3 ▸ by decide)
  exact LinearMap.congr_fun hg x

include hE hsc hν hm hj hi Q in
omit [LocallyOfFiniteType A.X.hom] in
/-- Over an algebraically closed field, the images of all points of the derived standard Levi
`D` of the centralizer of `ν` commute with the images of all points of the complementary A₂
subgroup `A`. -/
theorem SplitPinning.commute_derivedLevi_complementaryLevi [IsAlgClosed k]
    (hR : R.face.weightMap = characterPrecompInt R.torusMap)
    (hc : (torusCentralizer (R.pinning.inclusion ≫ i ≫ j)).IsRepresentedBy c)
    (hl : IsDerivedSubgroup l) (hA : IsSimplyConnected A)
    (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ D.X) (y : U ⟶ A.X) :
    Commute (x ≫ (i ≫ j).hom.hom) (y ≫ (l ≫ c).hom.hom) := by
  classical
  let P := p.rootDatum
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : P.IsReduced := p.isReduced
  have hnν (a : p.base.support) : 0 ≤ P.root' a.val ν := by
    rw [hν]
    split <;> omega
  have hD : IsSimplyConnected D := (p.standardLeviDerivedPinning ν hnν j hj i hi).2 hsc
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hjT : (torusCentralizer χ).IsRepresentedBy j :=
    (torusCentralizer_gm_eq_dynamicCentralizer χ).symm ▸ hj
  have hjc : IsClosedSubgroup j := isSplitTorus_gm.isClosedSubgroup_torusCentralizer χ hjT
  have hcc : IsClosedSubgroup c :=
    R.pinning.isSplitTorus.isClosedSubgroup_torusCentralizer _ hc
  -- The product of the two pinned tori and its map to the pinned torus of `G`.
  let S₁ := R.pinning.torus
  let S₂ := Q.pinning.torus
  let φ : CommGroupScheme.prod S₁ S₂ ⟶ p.torus :=
    CommGroupScheme.prodFst S₁ S₂ ≫ R.torusMap + CommGroupScheme.prodSnd S₁ S₂ ≫ Q.torusMap
  let iota := CommGroupScheme.groupHom φ ≫ p.inclusion
  have hφl : CommGroupScheme.prodInl S₁ S₂ ≫ φ = R.torusMap := by
    simp only [φ, Preadditive.comp_add, ← Category.assoc, CommGroupScheme.prodInl_fst,
      CommGroupScheme.prodInl_snd, Category.id_comp, Limits.zero_comp, add_zero]
  have hφr : CommGroupScheme.prodInr S₁ S₂ ≫ φ = Q.torusMap := by
    simp only [φ, Preadditive.comp_add, ← Category.assoc, CommGroupScheme.prodInr_fst,
      CommGroupScheme.prodInr_snd, Category.id_comp, Limits.zero_comp, zero_add]
  have hinl : CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ iota =
      R.pinning.inclusion ≫ i ≫ j := by
    calc CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ iota =
          CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂ ≫ φ) ≫ p.inclusion := rfl
      _ = _ := by rw [hφl, R.square]
  have hinr' : CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ iota =
      CommGroupScheme.groupHom Q.torusMap ≫ p.inclusion := by
    calc CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ iota =
          CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂ ≫ φ) ≫ p.inclusion := rfl
      _ = _ := by rw [hφr]
  have hinr : CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ iota =
      Q.pinning.inclusion ≫ l ≫ c := by
    rw [hinr', Q.square]
  -- The centralizer of `ν` centralizes the complementary torus.
  have hMQ : SubgroupFunctor.range j ≤
      torusCentralizer (CommGroupScheme.groupHom Q.torusMap ≫ p.inclusion) := by
    rw [hj.2]
    exact dynamicCentralizer_le_torusCentralizer_of_pairings p S₂ Q.pinning.isSplitTorus
      Q.torusMap ν (fun r hr x => root'_complementary_eq_zero p e ν m hm hν c l Q x hr)
  -- Generation by root subgroups.
  refine IsSemisimple.commute_of_rootSubgroups_commute hD.isSemisimple hA.isSemisimple
    R.pinning.inclusion ⟨R.pinning.isSplitTorus, R.pinning.isMaximalTorus.2.1⟩
    R.pinning.isMaximalTorus Q.pinning.inclusion
    ⟨Q.pinning.isSplitTorus, Q.pinning.isMaximalTorus.2.1⟩ Q.pinning.isMaximalTorus
    (i ≫ j) (hi.1.comp hjc) (l ≫ c) (hl.1.comp hcc) ?_ U x y
  intro α hα β hβ V x y hx hy
  have hx' : x ≫ (i ≫ j).hom.hom ∈ (RelativeRoot.subgroup
      (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ iota) α).carrier V := by
    rw [hinl]
    exact RelativeRoot.comp_mem_subgroup _ _ (i ≫ j) hx
  have hy' : y ≫ (l ≫ c).hom.hom ∈ (RelativeRoot.subgroup
      (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ iota) β).carrier V := by
    rw [hinr]
    exact RelativeRoot.comp_mem_subgroup _ _ (l ≫ c) hy
  have hxfix : x ≫ (i ≫ j).hom.hom ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ iota)).fixedSubgroup.carrier V := by
    rw [AutomorphicAction.conjugation_fixedSubgroup_eq_torusCentralizer, hinr']
    apply hMQ
    exact SubgroupFunctor.mem_range.mpr ⟨x ≫ i.hom.hom, by
      simp only [Grp.comp_hom_hom, Category.assoc]⟩
  have hyfix : y ≫ (l ≫ c).hom.hom ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ iota)).fixedSubgroup.carrier V := by
    rw [AutomorphicAction.conjugation_fixedSubgroup_eq_torusCentralizer, hinl, ← hc.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ l.hom.hom, by
      simp only [Grp.comp_hom_hom, Category.assoc]⟩
  have hα0 := (mem_relativeRoots.mp hα).1
  have hβ0 := (mem_relativeRoots.mp hβ).1
  refine RelativeRoot.commute_of_prod_no_strict_combinations R.pinning.isSplitTorus
    Q.pinning.isSplitTorus iota α β hα0 hβ0 ?_ hx' hxfix hy' hyfix
  -- No strictly positive combination of the two roots is a root of the product torus.
  intro n n' hn hn' hroot
  obtain ⟨_, δ, hδ, hφδ⟩ := (mem_roots_comp_iff p.isSplitTorus
    (R.pinning.isSplitTorus.tensor Q.pinning.isSplitTorus) φ p.inclusion _).mp hroot
  rw [← p.isRootDatum.2.1] at hδ
  obtain ⟨r, rfl⟩ := hδ
  have hrl : R.torusMap ≫ P.root r = n • α := by
    have h := congrArg (fun f => CommGroupScheme.prodInl S₁ S₂ ≫ f) hφδ
    simp only [Preadditive.comp_add, Preadditive.comp_nsmul, ← Category.assoc, hφl] at h
    rw [CommGroupScheme.prodInl_fst R.pinning.torus Q.pinning.torus,
      CommGroupScheme.prodInl_snd R.pinning.torus Q.pinning.torus, Category.id_comp,
      Limits.zero_comp, nsmul_zero, add_zero] at h
    exact h
  have hrr : Q.torusMap ≫ P.root r = n' • β := by
    have h := congrArg (fun f => CommGroupScheme.prodInr S₁ S₂ ≫ f) hφδ
    simp only [Preadditive.comp_add, Preadditive.comp_nsmul, ← Category.assoc, hφr] at h
    rw [CommGroupScheme.prodInr_fst R.pinning.torus Q.pinning.torus,
      CommGroupScheme.prodInr_snd R.pinning.torus Q.pinning.torus, Category.id_comp,
      Limits.zero_comp, nsmul_zero, zero_add] at h
    exact h
  -- The root `α` of the derived Levi comes from a root `r₁` of `G` on which `ν` vanishes.
  have hα' := hα
  rw [relativeRoots_eq_roots, ← R.pinning.isRootDatum.2.1] at hα'
  obtain ⟨k₁, hk₁⟩ := hα'
  let r₁ : p.rootIndex := (R.face.indexEquiv k₁).val
  have hr₁ : P.root' r₁ ν = 0 := (R.face.indexEquiv k₁).property
  have hαw : α = R.torusMap ≫ P.root r₁ := by
    rw [← hk₁, R.face.root_eq, hR]
    rfl
  have hM6 : ∀ a b : Fin 6, P.pairing (e.symm a).val (e.symm b).val = CartanMatrix.E 6 a b := by
    intro a b
    rw [hE]
    simp only [Equiv.apply_symm_apply]
  have hν6 : ∀ a : Fin 6,
      P.root' (e.symm a).val ν = if a ∈ shortArmAndCenter then m else 0 := by
    intro a
    rw [hν]
    simp only [Equiv.apply_symm_apply]
  -- Hence `ν` vanishes on `r`.
  have hrν : P.root' r ν = 0 := by
    apply root'_eq_zero_of_longArm_pairing_multiple P p.base e hM6 ν m hm hν6 r r₁ hr₁ n
      (by exact_mod_cast hn)
    intro v hv
    have hv0 : P.root' (e.symm v).val ν = 0 := by
      rw [hν6, ite_eq_right hv]
    obtain ⟨k₂, hk₂⟩ := R.face.exists_index hv0
    have hcor : P.coroot (e.symm v).val =
        R.face.coweightMap (R.pinning.rootDatum.coroot k₂) := by
      rw [R.face.coroot_eq, hk₂]
    rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing, hcor,
      ← R.face.pairing_comm, ← R.face.pairing_comm, hR]
    change R.pinning.rootDatum.toLinearMap (R.torusMap ≫ P.root r) _ =
      (n : ℤ) * R.pinning.rootDatum.toLinearMap (R.torusMap ≫ P.root r₁) _
    rw [hrl, ← hαw, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  -- So the restriction of `r` to the complementary torus is zero, and so is `β`.
  have hQzero : Q.torusMap ≫ P.root r = 0 := by
    apply RelativeRoot.eq_zero_of_latticePairing_eq_zero Q.pinning.isSplitTorus Q.span_eq
    intro x _
    have h0 := root'_complementary_eq_zero p e ν m hm hν c l Q x hrν
    change P.toLinearMap (P.root r) (x ≫ Q.torusMap) = 0 at h0
    rw [p.isRootDatum.1] at h0
    change gmEndEquiv k (x ≫ (Q.torusMap ≫ P.root r)) = 0
    rw [← Category.assoc]
    exact h0
  exact hβ0 (RelativeRoot.eq_zero_of_nsmul_eq_zero Q.pinning.isSplitTorus hn'
    (hrr.symm.trans hQzero))

include hE hsc hν hm hj hi R Q in
omit [LocallyOfFiniteType A.X.hom] in
/-- A closed subgroup of `G` containing the derived standard Levi `D` of the centralizer `M` of
`ν` and the complementary A₂ subgroup `A` contains `M`. -/
theorem SplitPinning.range_le_of_derivedLevi_complementaryLevi
    {D' : GroupScheme (Spec (CommRingCat.of k))} (i' : D' ⟶ G) (hi' : IsClosedSubgroup i')
    (hD : SubgroupFunctor.range (i ≫ j) ≤ SubgroupFunctor.range i')
    (hA : SubgroupFunctor.range (l ≫ c) ≤ SubgroupFunctor.range i') :
    SubgroupFunctor.range j ≤ SubgroupFunctor.range i' := by
  classical
  let P := p.rootDatum
  have hnν (a : p.base.support) : 0 ≤ P.root' a.val ν := by
    rw [hν]
    split <;> omega
  have hDsc : IsSimplyConnected D := (p.standardLeviDerivedPinning ν hnν j hj i hi).2 hsc
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hjT : (torusCentralizer χ).IsRepresentedBy j :=
    (torusCentralizer_gm_eq_dynamicCentralizer χ).symm ▸ hj
  have hjc : IsClosedSubgroup j := isSplitTorus_gm.isClosedSubgroup_torusCentralizer χ hjT
  -- Every coroot of `G` lands in `D'`.
  let L := cocharactersLandingIn p.inclusion (SubgroupFunctor.range i')
  have hRange := R.range_cocharacterMapInt_eq_span_simple hDsc hnν hj hi
  have hlong (a : Fin 6) (ha : a ∉ shortArmAndCenter) : P.coroot (e.symm a).val ∈ L := by
    have hz : P.root' (e.symm a).val ν = 0 := by
      rw [hν, Equiv.apply_symm_apply, ite_eq_right ha]
    have hmem : P.coroot (e.symm a).val ∈
        LinearMap.range (RealTorusSpace.cocharacterMapInt R.torusMap) := by
      rw [hRange]
      exact Submodule.subset_span ⟨(e.symm a).val, ⟨(e.symm a).property, hz⟩, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    rw [← hx]
    exact comp_mem_cocharactersLandingIn p.inclusion R.torusMap R.pinning.inclusion (i ≫ j)
      R.square _ hD x
  have hsA : Q.shortArmCoweight ≫ Q.torusMap ∈ L :=
    comp_mem_cocharactersLandingIn p.inclusion Q.torusMap Q.pinning.inclusion (l ≫ c)
      Q.square _ hA _
  have hcC : Q.centerCoweight ≫ Q.torusMap ∈ L :=
    comp_mem_cocharactersLandingIn p.inclusion Q.torusMap Q.pinning.inclusion (l ≫ c)
      Q.square _ hA _
  have hpair (a : p.base.support) (b : Fin 6) :
      p.rootDatum.root' a.val (p.rootDatum.coroot (e.symm b).val) =
        CartanMatrix.E 6 (e a) b := by
    change P.toLinearMap (P.root a.val) (P.coroot (e.symm b).val) = _
    rw [RootPairing.root_coroot_eq_pairing, hE, Equiv.apply_symm_apply]
  have h1 : P.coroot (e.symm 1).val = (2 : ℤ) • (Q.shortArmCoweight ≫ Q.torusMap) -
      Q.centerCoweight ≫ Q.torusMap := by
    apply cocharacter_eq_of_simple_pairings' p hsc
    intro a
    rw [map_sub, map_zsmul, Q.shortArm_pairing, Q.center_pairing, hpair]
    generalize e a = v
    revert v
    decide
  have h3 : (3 : ℤ) • P.coroot (e.symm 3).val = Q.shortArmCoweight ≫ Q.torusMap -
      P.coroot (e.symm 0).val - (2 : ℤ) • P.coroot (e.symm 1).val -
      (2 : ℤ) • P.coroot (e.symm 2).val - (2 : ℤ) • P.coroot (e.symm 4).val -
      P.coroot (e.symm 5).val := by
    apply cocharacter_eq_of_simple_pairings' p hsc
    intro a
    simp only [map_sub, map_zsmul, Q.shortArm_pairing]
    rw [hpair, hpair, hpair, hpair, hpair, hpair]
    generalize e a = v
    revert v
    decide
  have hmem1 : P.coroot (e.symm 1).val ∈ L := by
    rw [h1]
    exact sub_mem (Submodule.smul_mem _ _ hsA) hcC
  have hmem3 : P.coroot (e.symm 3).val ∈ L := by
    apply mem_cocharactersLandingIn_of_zsmul_mem p.inclusion hi' (m := 3) (by norm_num)
    change (3 : ℤ) • P.coroot (e.symm 3).val ∈ L
    rw [h3]
    refine sub_mem (sub_mem (sub_mem (sub_mem (sub_mem hsA ?_) ?_) ?_) ?_) ?_
    · exact hlong 0 (by decide)
    · exact Submodule.smul_mem _ _ hmem1
    · exact Submodule.smul_mem _ _ (hlong 2 (by decide))
    · exact Submodule.smul_mem _ _ (hlong 4 (by decide))
    · exact hlong 5 (by decide)
  have hall (a : Fin 6) : P.coroot (e.symm a).val ∈ L := by
    fin_cases a
    · exact hlong 0 (by decide)
    · exact hmem1
    · exact hlong 2 (by decide)
    · exact hmem3
    · exact hlong 4 (by decide)
    · exact hlong 5 (by decide)
  have hL : L = ⊤ := by
    let : Fintype p.rootIndex := Fintype.ofFinite _
    have hspan := splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion
      p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum p.isReduced
    rw [eq_top_iff, ← hspan, ← p.base.span_coroot_support, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have h := hall (e ⟨a, Finset.mem_coe.mp ha⟩)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hT : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range i' :=
    p.isSplitTorus.range_le_of_cocharacters p.inclusion _ hL
  -- `M` is the product of its central torus and its derived subgroup.
  have hM := dynamicCentralizerReductive k G p.isConnectedReductive χ M j hjc hj
  obtain ⟨Z, D₀, iZ, d₀, _, _, _, _, hZc, hd₀, hepi⟩ := reductiveCentralDerivedProduct k M hM
  have ht : SubgroupFunctor.range p.inclusion ≤ torusCentralizer χ := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact (range_le_torusCentralizer p.inclusion).trans
      (torusCentralizer_le_dynamicCentralizer p.inclusion _)
  let t := hjT.liftOfLE p.inclusion ht
  have htcomp : t ≫ j = p.inclusion := hjT.liftOfLE_comp _ _
  have htmax : IsMaximalTorus t := IsMaximalTorus.of_comp hjc (htcomp.symm ▸ p.isMaximalTorus)
  have hcentM := maximalTorusCentralizer k M hM p.torus t htmax
  let F' := (SubgroupFunctor.range i').comap j
  have hF' : F'.HasClosedRepresentative := by
    let : IsClosedImmersion i'.hom.hom.left := hi'
    let : Mono i'.hom.hom := Over.mono_of_mono_left _
    exact ⟨_, subgroupIntersectionFst j i', isClosedSubgroup_subgroupIntersectionFst j hi',
      (show (SubgroupFunctor.range i').IsRepresentedBy i' from
        ⟨inferInstance, rfl⟩).comap_subgroupIntersectionFst hi' j⟩
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion j.hom.hom.left := hjc
  have : IsAffine M.X.left := isAffine_of_isAffineHom j.hom.hom.left
  let : Epi (subgroupProductMap iZ d₀) := hepi
  have hZ : SubgroupFunctor.range iZ ≤ F' := by
    intro U x hx
    have hx' := hZc.range_le_torusCentralizer t U hx
    rw [hcentM] at hx'
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx'
    change (y ≫ t.hom.hom) ≫ j.hom.hom ∈ (SubgroupFunctor.range i').carrier U
    apply hT
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [← htcomp]
    simp only [Grp.comp_hom_hom, Category.assoc]
  have hD₀ : SubgroupFunctor.range d₀ ≤ F' := by
    rw [hd₀.2, ← hi.2]
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    change (y ≫ i.hom.hom) ≫ j.hom.hom ∈ (SubgroupFunctor.range i').carrier U
    apply hD
    exact SubgroupFunctor.mem_range.mpr ⟨y, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  have htop := SubgroupFunctor.eq_top_of_hasClosedRepresentative_of_epi_subgroupProductMap hF'
    iZ d₀ hZ hD₀
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ∈ F'.carrier U := by
    rw [htop]
    exact Subgroup.mem_top _
  exact hy

end Complement

end Langlands.GroupScheme
