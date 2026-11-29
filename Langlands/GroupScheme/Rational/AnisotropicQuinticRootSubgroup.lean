import Langlands.GroupScheme.Rational.AnisotropicQuinticRootOrbitCartan
import Langlands.LinearAlgebra.TypeA4RootSpan
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.DynamicCocharacterTower
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Descent.GaloisSubgroupTransport
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Torus.SplitPartCharacterTrace
import Langlands.GroupScheme.SubgroupFunctor.EtaleContainment
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.GroupScheme.Reductive.SeparablyClosedAlmostSimpleAbsoluteProof
import Langlands.GroupScheme.SimplyConnected.FactorCartanComponent
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # A derived Levi subgroup from a quintic root orbit -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.LinearAlgebra.RationalSpan
open Langlands.LinearAlgebra.RootDatumZeroFace
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

private local instance affineBC {S B : Scheme.{u}} (b : B ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBC {S B : Scheme.{u}} (b : B ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

private local instance affineFieldBC {F L : Type u} [Field F] [Field L] [Algebra F L]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsAffine ((GroupScheme.baseChange (algebraBaseMap F L)).obj G).X.left :=
  isAffine_of_isAffineHom ((GroupScheme.baseChange (algebraBaseMap F L)).obj G).X.hom

private def quinticPowerEquiv (F L : Type u) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (hL : Module.finrank F L = 5) [Fintype (L ≃ₐ[F] L)]
    (σ : L ≃ₐ[F] L) (hσ : orderOf σ = 5) : ZMod 5 ≃ (L ≃ₐ[F] L) := by
  let f (t : ZMod 5) : L ≃ₐ[F] L := σ ^ t.val
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, ?_⟩
  · intro t s he
    apply ZMod.val_injective 5
    apply pow_injOn_Iio_orderOf (x := σ) _ _ he
    · rw [Set.mem_Iio, hσ]
      exact ZMod.val_lt t
    · rw [Set.mem_Iio, hσ]
      exact ZMod.val_lt s
  · rw [ZMod.card, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hL]

private def quinticOrder (s : ZMod 5) (hs : s = 1 ∨ s = 2) : Fin 5 ≃ ZMod 5 :=
  Equiv.ofBijective (fun t => s * (t.val : ZMod 5)) (by rcases hs with rfl | rfl <;> decide)

private theorem span_quintic {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v : ZMod 5 → V) (hzero : ∑ t, v t = 0) (s : ZMod 5) (hs : s = 1 ∨ s = 2) :
    Submodule.span R (Set.range fun t : Fin 4 => v (s * (t.val : ZMod 5))) =
      Submodule.span R (Set.range v) := by
  let e := quinticOrder s hs
  let A := Submodule.span R (Set.range fun t : Fin 4 => v (s * (t.val : ZMod 5)))
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨t, rfl⟩
    exact Set.mem_range_self (s * (t.val : ZMod 5))
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective t
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hsum : ∑ j : Fin 5, v (e j) = 0 := (e.sum_comp v).trans hzero
      rw [Fin.sum_univ_castSucc] at hsum
      have hmem : ∑ i : Fin 4, v (e i.castSucc) ∈ A :=
        Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)
      have he : v (e (Fin.last 4)) = -(∑ i : Fin 4, v (e i.castSucc)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hsum
      rw [he]
      exact A.neg_mem hmem
    · exact Submodule.subset_span (Set.mem_range_self i)

section Orbit

variable (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [Fintype (L ≃ₐ[F] L)]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom]
  (i : T.toGrp ⟶ G)

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F L)
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F L)
local notation "TL" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) T

private theorem cocharacter_orbitSum_zero (hA : IsAnisotropic T.toGrp)
    (ξ : cocharacterLattice (TL)) : CocharacterAveraging.galoisOrbitSum F L T ξ = 0 := by
  let x := CocharacterAveraging.descendedOrbitSum F L T ξ
  have hx : CommGroupScheme.groupHom x = 0 :=
    hA.hom_eq_zero_of_isSplitTorus isSplitTorus_gm (CommGroupScheme.groupHom x)
  have hz : x = 0 := congrArg Additive.ofMul hx
  rw [← CocharacterAveraging.baseChange_descendedOrbitSum]
  change cocharacterLattice.baseChange (algebraBaseMap F L) T x = 0
  rw [hz, map_zero]

private theorem character_orbitSum_zero (hT : IsSplitTorus (TL).toGrp)
    (hA : IsAnisotropic T.toGrp) (α : characterLattice (TL)) :
    CharacterAveraging.galoisOrbitSum F L T α = 0 := by
  apply hT.isPerfPair_latticePairing.bijective_left.injective
  ext ν
  change latticePairing (TL) (CharacterAveraging.galoisOrbitSum F L T α) ν =
    latticePairing (TL) 0 ν
  rw [CharacterAveraging.latticePairing_galoisOrbitSum, cocharacter_orbitSum_zero F L hA]
  simp

variable {J : Type u}
  {P : RootDatum J (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))}
  (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P)

private theorem root_orbit_zero (hT : IsSplitTorus (TL).toGrp) (hA : IsAnisotropic T.toGrp)
    (e : ZMod 5 ≃ (L ≃ₐ[F] L)) (a : J) :
    ∑ t : ZMod 5, P.root (hP.galoisRootIndexEquiv F L i (e t) a) = 0 := by
  calc
    _ = CharacterAveraging.galoisOrbitSum F L T (P.root a) := by
      apply Fintype.sum_equiv e
      intro t
      exact hP.galoisRootIndexEquiv_root F L i (e t) a
    _ = 0 := character_orbitSum_zero F L hT hA _

omit [FiniteDimensional F L] [IsGalois F L] [Fintype (L ≃ₐ[F] L)] [IsAffineHom T.X.hom] in
private theorem mem_rationalRootOrbitSpan_iff_galois (a : J) (τ : L ≃ₐ[F] L) (j : J) :
    let W := ratSpan (Set.range fun σ : L ≃ₐ[F] L => P.root (hP.galoisRootIndexEquiv F L i σ a))
    toRat (P.root (hP.galoisRootIndexEquiv F L i τ j)) ∈ W ↔ toRat (P.root j) ∈ W := by
  let ρ := hP.galoisRootIndexAction F L i
  let A := Set.range fun σ : L ≃ₐ[F] L => P.root (ρ σ a)
  let W := ratSpan A
  let φ (τ : L ≃ₐ[F] L) := characterLattice.galoisEquiv F L T τ
  have hmap (τ : L ≃ₐ[F] L) : W.map (ratAut (φ τ)).toLinearMap = W := by
    rw [map_ratSpan]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      refine ⟨τ * σ, ?_⟩
      change P.root (ρ (τ * σ) a) = (φ τ) (P.root (ρ σ a))
      rw [map_mul, Equiv.Perm.mul_apply]
      exact hP.galoisRootIndexEquiv_root F L i τ (ρ σ a)
    · rintro ⟨σ, rfl⟩
      refine ⟨_, ⟨τ⁻¹ * σ, rfl⟩, ?_⟩
      change characterLattice.galoisRepresentation F L T τ (P.root (ρ (τ⁻¹ * σ) a)) = _
      rw [← hP.galoisRootIndexEquiv_root F L i τ]
      change P.root (ρ τ (ρ (τ⁻¹ * σ) a)) = P.root (ρ σ a)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hβ : toRat (P.root (ρ τ j)) = ratAut (φ τ) (toRat (P.root j)) := by
    rw [ratAut_toRat]
    exact congrArg toRat (hP.galoisRootIndexEquiv_root F L i τ j)
  change toRat (P.root (ρ τ j)) ∈ W ↔ toRat (P.root j) ∈ W
  rw [hβ]
  constructor
  · intro h
    rw [← hmap τ] at h
    obtain ⟨x, hx, he⟩ := h
    exact (ratAut (φ τ)).injective he ▸ hx
  · intro h
    rw [← hmap τ]
    exact ⟨_, h, rfl⟩

omit [FiniteDimensional F L] [Fintype (L ≃ₐ[F] L)] [IsAffineHom T.X.hom] in
private theorem cocharacter_centralizer_descends
    [LocallyOfFiniteType G.X.hom] (hsc : IsSimplyConnected G)
    (hT : IsSplitTorus (TL).toGrp) (ν : cocharacterLattice TL)
    (a : J)
    (hν : ∀ j, latticePairing TL (P.root j) ν = 0 ↔
      toRat (P.root j) ∈ ratSpan
        (Set.range fun τ : L ≃ₐ[F] L => P.root (hP.galoisRootIndexEquiv F L i τ a))) :
    let χ := CommGroupScheme.groupHom ν ≫ (BC).map i
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (h : H ⟶ G)
      (z : (BC).obj H ≅ Dynamic.Affine.centralizerScheme χ),
      IsClosedSubgroup h ∧ (BC).map h = z.hom ≫ Dynamic.Affine.centralizerHom χ := by
  let b := algebraBaseMap F L
  let GK := (BC).obj G
  let iL : (TL).toGrp ⟶ GK := (BC).map i
  have hGK := connectedReductiveFieldExtensionStatement F L G hsc.isSemisimple.isConnectedReductive
  let : Smooth GK.X.hom := hGK.smooth
  let : ConnectedSpace GK.X.left := hGK.connectedSpace
  let : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
  let χ := CommGroupScheme.groupHom ν ≫ (BC).map i
  let m := Dynamic.Affine.centralizerHom χ
  have hm := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  have hz (τ : L ≃ₐ[F] L) (α : characterLattice TL) (hα : α ∈ relativeRoots iL) :
      latticePairing TL α (cocharacterLattice.galoisRepresentation F L T τ ν) = 0 ↔
        latticePairing TL α ν = 0 := by
    have hα' : α ∈ Set.range P.root := by
      exact hP.2.1.symm ▸ hα
    obtain ⟨j, rfl⟩ := hα'
    rw [latticePairing_galoisRepresentation_right F L T τ,
      ← hP.galoisRootIndexEquiv_root F L i τ⁻¹ j, hν (hP.galoisRootIndexEquiv F L i τ⁻¹ j), hν j]
    exact mem_rationalRootOrbitSpan_iff_galois F L i hP a τ⁻¹ j
  have hg (τ : L ≃ₐ[F] L) : SubgroupFunctor.range (radicalGaloisHom m τ) =
      SubgroupFunctor.range m := by
    let c := galoisBaseMap F L τ
    let hc := galoisBaseMap_over F L τ
    have h := SubgroupFunctor.descentTransport_range b c hc G m
    change SubgroupFunctor.galoisTransport F L G τ (SubgroupFunctor.range m) =
      SubgroupFunctor.range (radicalGaloisHom m τ) at h
    rw [← h, (Dynamic.Affine.isRepresentedBy_centralizerHom χ).2]
    change SubgroupFunctor.galoisTransport F L G τ (Dynamic.centralizer
      (CommGroupScheme.groupHom ν ≫ (BC).map i)) = _
    rw [← centralizer_galoisRepresentation i τ ν]
    apply le_antisymm
    · exact dynamicCentralizer_le_of_root_zero_imp dynamicConnected hT iL _ _
        (fun α hα => (hz τ α hα).mp)
    · exact dynamicCentralizer_le_of_root_zero_imp dynamicConnected hT iL _ _
        (fun α hα => (hz τ α hα).mpr)
  obtain ⟨H, h, z, _, hh, he⟩ := Descent.GaloisInvariantClosedSubgroup.exists_descent hm hg
  exact ⟨H, h, z, hh, he⟩

omit [IsGalois F L] [Fintype (L ≃ₐ[F] L)] [IsAffineHom G.X.hom] [IsAffineHom T.X.hom] in
private theorem closed_subgroup_contains_of_baseChange
    {H : GroupScheme (Spec (CommRingCat.of F))} (h : H ⟶ G) (hh : IsClosedSubgroup h)
    (hle : SubgroupFunctor.range ((BC).map i) ≤ SubgroupFunctor.range ((BC).map h)) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range h := by
  let b := algebraBaseMap F L
  obtain ⟨hsurj, hflat, _⟩ := fieldExtension_fpqc F L
  let : Surjective b := hsurj
  let : Flat b := hflat
  let : LocallyOfFinitePresentation b :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp
        (inferInstance : Algebra.FiniteType F L)))
  let : IsClosedImmersion h.hom.hom.left := hh
  let : Mono h.hom.hom := Over.mono_of_mono_left _
  apply SubgroupFunctor.le_range_of_fppf_baseChange_le b h
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
  exact hle

end Orbit

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem base_root_pos_iff_of_nonneg_simple
    {J : Type u} {M N : Type v} [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N)
    (B : P.Base) (ν : N) (hν : ∀ j ∈ B.support, 0 ≤ P.root' j ν)
    (j : J) (hj : P.root' j ν ≠ 0) : B.IsPos j ↔ 0 < P.root' j ν := by
  let f := P.toLinearMap.flip ν
  have h (x) (hx : x ∈ AddSubmonoid.closure (P.root '' B.support)) : 0 ≤ f x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact hν a ha
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  constructor
  · intro hp
    have hm : P.root j ∈ AddSubmonoid.closure (P.root '' B.support) :=
      (@isPos_iff_mem_closure J M N _ _ P B j).mp hp
    exact lt_of_le_of_ne (h (P.root j) hm) hj.symm
  · intro hpos
    by_contra hnp
    have hm : -P.root j ∈ AddSubmonoid.closure (P.root '' B.support) :=
      (@neg_mem_closure_iff_not_isPos J M N _ _ P B j).mpr hnp
    have hzero := h (-P.root j) hm
    rw [map_neg] at hzero
    exact (not_lt_of_ge (neg_nonneg.mp hzero)) hpos

private theorem cartanA4_chain_injective {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum J M N) (a : Fin 4 → J)
    (hA : ∀ x y, P.pairing (a x) (a y) = CartanMatrix.A 4 x y) : Function.Injective a := by
  intro x y h
  have hxy := hA x y
  rw [h, P.pairing_same] at hxy
  exact (show ∀ i j : Fin 4, (2 : ℤ) = CartanMatrix.A 4 i j → i = j by decide) x y hxy

private theorem exists_typeA_titsNumbering_of_splitPinning
    {F L : Type u} [Field F] [Field L] [Algebra F L] [Algebra.IsSeparable F L]
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
    (d : TitsIndexData D) (q : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F L)).obj D))
    {n : ℕ} (e : q.base.support ≃ Fin n)
    (hA : ∀ x y, q.rootDatum.pairing x.val y.val = CartanMatrix.A n (e x) (e y)) :
    ∃ f : d.Vertex ≃ Fin n, ∀ x y, d.cartan x y = CartanMatrix.A n (f x) (f y) := by
  let E := SeparableClosure F
  let emb : L →ₐ[F] E := IsSepClosed.lift
  let : Algebra L E := emb.toRingHom.toAlgebra
  let : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  let : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) L
  let qE := q.baseChange (F := E)
  obtain ⟨r, hr⟩ := qE.exists_rootDatumEquiv_base_of_iso d.pinning.toSplitPinning
    (GaloisPointComparison.towerBaseChangeIso F L E D)
  let v : q.base.support ≃ d.Vertex :=
    (q.baseChangeSimpleEquiv (F := E)).trans (r.indexEquiv.subtypeEquiv hr)
  refine ⟨v.symm.trans e, ?_⟩
  intro x y
  obtain ⟨x, rfl⟩ := v.surjective x
  obtain ⟨y, rfl⟩ := v.surjective y
  change d.cartan (v x) (v y) = CartanMatrix.A n (e (v.symm (v x))) (e (v.symm (v y)))
  rw [v.symm_apply_apply, v.symm_apply_apply]
  have hp : d.cartan (v x) (v y) = q.rootDatum.pairing x.val y.val :=
    (r.comp (q.baseChangeRootDatumEquiv (F := E))).toHom.pairing
  exact hp.trans (hA x y)

private theorem isAbsolutelyAlmostSimple_of_connectedCartan
    {F : Type u} [Field F] {D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom]
    (hsc : IsSimplyConnected D) (d : TitsIndexData D) (a : d.Vertex)
    (hconn : ∀ b, d.CartanConnected a b) : IsAbsolutelyAlmostSimple D := by
  let E := SeparableClosure F
  let D_E := (GroupScheme.baseChange (algebraBaseMap F E)).obj D
  have hscE : IsSimplyConnected D_E := isSimplyConnectedFieldExtension F E D hsc
  let hsem := hscE.isSemisimple
  let : IsAffineHom D_E.X.hom := hsem.isConnectedReductive.isAffineHom
  let : Smooth D_E.X.hom := hsem.isConnectedReductive.smooth
  let P := hscE.almostSimpleProduct
  let p := d.pinning.toSplitPinning
  have hfactor (i : P.Index) : ∃ b : d.Vertex, d.geometricFactorIndex P hsem b = i := by
    let t := P.factorMaximalTorus hsem.isConnectedReductive p.inclusion
      p.isSplitTorus p.isMaximalTorus i
    let hpart := (P.isAlmostSimple i).isSemisimple.isConnectedReductive
    let : IsAffineHom (P.factor i).X.hom := hpart.isAffineHom
    obtain ⟨J, hJ, R, hR, hRred⟩ :=
      rootDatumExistence E (P.factor i) hpart t.torus t.split t.subgroupHom t.isMaximalTorus
    let : Finite J := hJ
    let : R.IsReduced := hRred
    obtain ⟨α, hα⟩ :=
      (P.isAlmostSimple i).relativeRoots_nonempty_of_split_maximalTorus t.subgroupHom
        t.split t.isMaximalTorus
    let : Nonempty J := ⟨hR.relativeRootIndex ⟨α, hα⟩⟩
    let B := t.inducedBase P hsem p hR
    obtain ⟨x⟩ : Nonempty B.support := B.support_nonempty.to_subtype
    let y := t.simpleRootIndexEquiv P hsem p hR x
    exact ⟨y.val, y.property⟩
  let : Subsingleton P.Index := ⟨by
    intro i j
    obtain ⟨b, rfl⟩ := hfactor i
    obtain ⟨c, rfl⟩ := hfactor j
    exact (d.geometricFactorIndex_eq_of_cartanConnected P hsem (hconn b)).symm.trans
      (d.geometricFactorIndex_eq_of_cartanConnected P hsem (hconn c))⟩
  let : Unique P.Index := uniqueOfSubsingleton (d.geometricFactorIndex P hsem a)
  have hE : IsAlmostSimple D_E :=
    (P.isAlmostSimple (default : P.Index)).of_iso (P.iso ≪≫ productUniqueIso P.factor)
  exact IsAbsolutelyAlmostSimple.of_fieldExtension (K := E)
    (separablyClosedAlmostSimpleAbsolute E D_E hE)

/-- The derived group of the Levi supported on a quintic root orbit descends with its
intersection torus. Its simple roots have Cartan matrix `A₄` and its actual cocharacter
image is generated over `ℤ` by the five coroots in the orbit. -/
theorem IsRootDatumOf.exists_quinticRootOrbit_typeA4Subgroup
    (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (hL : Module.finrank F L = 5)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hsc : IsSimplyConnected G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom]
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (hA : IsAnisotropic T.toGrp)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    {J : Type u} [Finite J]
    {P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))}
    [P.IsReduced]
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P)
    (hsym : ∀ x y, P.pairing x y = P.pairing y x)
    (a : J) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (j : D ⟶ G) (hj : IsClosedSubgroup j)
      (S : CommGroupScheme (Spec (CommRingCat.of F))) (θ : S ⟶ T) (f : S.toGrp ⟶ D),
      haveI := hj.isAffineHom
      ∃ (_ : LocallyOfFiniteType D.X.hom),
        IsSimplyConnected D ∧ IsAbsolutelyAlmostSimple D ∧ IsMaximalTorus f ∧
        IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp ∧
        IsClosedSubgroup (CommGroupScheme.groupHom θ) ∧
        f ≫ j = CommGroupScheme.groupHom θ ≫ i ∧
        (SubgroupFunctor.range j).IsNormalizedBy (SubgroupFunctor.range i) ∧
        LinearMap.range (RealTorusSpace.cocharacterMapInt
          ((CommGroupScheme.baseChange (algebraBaseMap F L)).map θ)) =
            Submodule.span ℤ (Set.range fun τ : L ≃ₐ[F] L =>
              P.coroot (hP.galoisRootIndexEquiv F L i τ a)) ∧
        ∃ (d : TitsIndexData D) (e : d.Vertex ≃ Fin 4),
          ∀ x y, d.cartan x y = CartanMatrix.A 4 (e x) (e y) := by
  let b := algebraBaseMap F L
  let BL := GroupScheme.baseChange b
  let CL := CommGroupScheme.baseChange b
  let G_L := BL.obj G
  let TL := CL.obj T
  let iL : TL.toGrp ⟶ G_L := BL.map i
  let : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  have hcard : Fintype.card (L ≃ₐ[F] L) = 5 := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hL]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card (G := L ≃ₐ[F] L) 5 (by rw [hcard])
  let gal := quinticPowerEquiv F L hL σ hσ
  let r (t : ZMod 5) := hP.galoisRootIndexEquiv F L i (gal t) a
  obtain ⟨hc0, s, hs, hcart⟩ :=
    hP.exists_quinticRootOrbit_cartanA4 F L hL i hT hA (hi.2.1.baseChange b) hsym σ hσ a
  change (∑ t, P.coroot (r t)) = 0 at hc0
  let chain (t : Fin 4) := r (s * (t.val : ZMod 5))
  change ∀ x y, P.pairing (chain x) (chain y) = CartanMatrix.A 4 x y at hcart
  have hroot0 := root_orbit_zero F L i hP hT hA gal a
  have hrootRat0 : ∑ t, toRat (P.root (r t)) = 0 := by rw [← map_sum, hroot0, map_zero]
  have hrange : Set.range (fun t => P.root (r t)) =
      Set.range (fun τ : L ≃ₐ[F] L => P.root (hP.galoisRootIndexEquiv F L i τ a)) :=
    gal.surjective.range_comp (fun τ => P.root (hP.galoisRootIndexEquiv F L i τ a))
  have hcRange : Set.range (fun t => P.coroot (r t)) =
      Set.range (fun τ : L ≃ₐ[F] L => P.coroot (hP.galoisRootIndexEquiv F L i τ a)) :=
    gal.surjective.range_comp (fun τ => P.coroot (hP.galoisRootIndexEquiv F L i τ a))
  let : Module.Free ℤ (characterLattice TL) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  let : Module.Finite ℤ (characterLattice TL) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).2
  obtain ⟨B, g, hgpos, hgzero, hsimple⟩ :=
    Langlands.LinearAlgebra.exists_base_zero_face_of_cartanA4 P hsym chain hcart
  obtain ⟨ν, hν⟩ := hT.isPerfPair_latticePairing.bijective_right.surjective g
  have hνg (z : characterLattice TL) : latticePairing TL z ν = g z :=
    LinearMap.congr_fun hν z
  have hνroot (m : J) : P.root' m ν = g (P.root m) := by
    change P.toLinearMap (P.root m) ν = _
    rw [hP.1, hνg]
  have hνzero (m : J) : latticePairing TL (P.root m) ν = 0 ↔
      toRat (P.root m) ∈ ratSpan
        (Set.range fun τ : L ≃ₐ[F] L => P.root (hP.galoisRootIndexEquiv F L i τ a)) := by
    rw [hνg, hgzero, span_quintic (fun t => toRat (P.root (r t))) hrootRat0 s hs, ← hrange]
    change _ ∈ Submodule.span ℚ (Set.range fun t => toRat (P.root (r t))) ↔
      _ ∈ Submodule.span ℚ (toRat '' Set.range (fun t => P.root (r t)))
    rw [← Set.range_comp']
  let χ := CommGroupScheme.groupHom ν ≫ iL
  let M := Dynamic.Affine.centralizerScheme χ
  let m : M ⟶ G_L := Dynamic.Affine.centralizerHom χ
  have hm : (torusCentralizer χ).IsRepresentedBy m :=
    (torusCentralizer_gm_eq_dynamicCentralizer χ).symm ▸ Dynamic.Affine.isRepresentedBy_centralizerHom χ
  obtain ⟨H, h, z₀, hh, hfac₀⟩ := cocharacter_centralizer_descends F L i hP hsc hT ν a hνzero
  let z : BL.obj H ≅ M := z₀
  have hfac : BL.map h = z.hom ≫ m := hfac₀
  have hGL := connectedReductiveFieldExtensionStatement F L G hsc.isSemisimple.isConnectedReductive
  have hM := splitTorusCentralizerReductive L G_L hGL (Gm _) χ isSplitTorus_gm M m hm
  have hH := IsConnectedReductive.of_fieldExtension (K := L) (hM.of_iso z)
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : Smooth H.X.hom := hH.smooth
  obtain ⟨D, d, hDa, hDf, hd⟩ := derivedSubgroupRepresentability F H
  let : IsAffineHom D.X.hom := hDa
  let : LocallyOfFiniteType D.X.hom := hDf
  let : IsClosedImmersion h.hom.hom.left := hh
  let : IsClosedImmersion d.hom.hom.left := hd.1
  let : Mono d.hom.hom := Over.mono_of_mono_left _
  let hrep : (SubgroupFunctor.range h).IsRepresentedBy h := ⟨Over.mono_of_mono_left _, rfl⟩
  have hcont : SubgroupFunctor.range i ≤ SubgroupFunctor.range h := by
    apply closed_subgroup_contains_of_baseChange F L i h hh
    rw [hfac, SubgroupFunctor.range_iso_comp, hm.2]
    exact range_le_torusCentralizer_of_factor χ iL (CommGroupScheme.groupHom ν) rfl
  let t := hrep.factorHom i hcont
  have hti : t ≫ h = i := hrep.factorHom_comp i hcont
  have ht : IsMaximalTorus t := IsMaximalTorus.of_comp hh (hti.symm ▸ hi)
  let S := commutativeSubgroupIntersection t d
  let θ : S ⟶ T := Additive.ofMul (commutativeSubgroupIntersectionFst t d)
  let f : S.toGrp ⟶ D := commutativeSubgroupIntersectionSnd t d
  have hθ := isClosedSubgroup_commutativeSubgroupIntersectionFst t d hd.1
  have hf := isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hH d hd t ht
  have hsq : CommGroupScheme.groupHom θ ≫ t = f ≫ d :=
    commutativeSubgroupIntersection_condition t d
  let dL := BL.map d ≫ z.hom
  have hdL : IsDerivedSubgroup dL := by
    let hdL := hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b H)
    refine ⟨hdL.1.comp_iso z, ?_⟩
    dsimp only [dL]
    rw [SubgroupFunctor.range_comp_iso, hdL.2]
    exact derivedSubgroup_comap_iso z.symm
  have hscDL : IsSimplyConnected (BL.obj D) := by
    let : IsSeparated G_L.X.hom := inferInstance
    let W := isSplitTorus_gm.dominantFactorization χ
    refine splitTorusCentralizerDerivedSimplyConnected L G_L
      (isSimplyConnectedFieldExtension F L G hsc) W.image W.inclusion
      W.isSplitSubtorus M m ?_ _ dL hdL
    rw [← dynamicCentralizer_eq_torusCentralizer_image χ W]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hscD := (isSimplyConnected_fieldExtension_iff (K := L) D).mp hscDL
  let tL : TL.toGrp ⟶ M := BL.map t ≫ z.hom
  have htLi : tL ≫ m = iL := by
    rw [Category.assoc, ← hfac, ← Functor.map_comp, hti]
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  have hiL : IsMaximalTorus iL := (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
  have htL : IsMaximalTorus tL := IsMaximalTorus.of_comp
    (Dynamic.Affine.isClosedSubgroup_centralizerHom χ) (htLi.symm ▸ hiL)
  let SL := CL.obj S
  let θL : SL ⟶ TL := CL.map θ
  let fL : SL.toGrp ⟶ BL.obj D := BL.map f
  have hθL : IsClosedSubgroup (CommGroupScheme.groupHom θL) := hθ.baseChange b
  let : Smooth D.X.hom := hscD.isSemisimple.isConnectedReductive.smooth
  have hfL : IsMaximalTorus fL := (maximalTorusBaseChange F L D S f hf.1 hf.2.1).mp hf
  have hSL := hfL.1.isSplitTorus_of_closed_in_split hT θL hθL
  have hsqL : fL ≫ dL = CommGroupScheme.groupHom θL ≫ tL := by
    change BL.map f ≫ BL.map d ≫ z.hom = BL.map (CommGroupScheme.groupHom θ) ≫ BL.map t ≫ z.hom
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hsq]
  have hDL := hscDL.isSemisimple.isConnectedReductive
  obtain ⟨K, hK, Q, hQ, hQred⟩ := rootDatumExistence L (BL.obj D) hDL SL hSL fL hfL
  let : Finite K := hK
  let : Q.IsReduced := hQred
  obtain ⟨w, hw⟩ := exists_derivedCentralizerRootEquiv χ isSplitTorus_gm m hm hM iL hT hP
    tL htLi htL ν rfl dL hdL fL hSL hfL θL hsqL hQ
  have hzero (x : J) : ν ≫ P.root x = 0 ↔ P.root' x ν = 0 := by
    change _ ↔ P.toLinearMap (P.root x) ν = _
    rw [hP.1, latticePairing_apply]
    exact (gmEndEquiv L).map_eq_zero_iff.symm
  let : Mono (CommGroupScheme.groupHom θL).hom.hom.left := hθL.mono
  let Φ : FaceDatum P B ν Q :=
    { sign := base_root_pos_iff_of_nonneg_simple P B ν (fun x hx => by rw [hνroot]; exact hgpos x hx)
      weightMap := characterPrecompInt θL
      coweightMap := RealTorusSpace.cocharacterMapInt θL
      coweightMap_injective := RealTorusSpace.cocharacterMapInt_injective _
      pairing_comm := fun x y => by rw [hQ.1, hP.1]; exact latticePairing_precomp _ _ _
      indexEquiv := w.trans (Equiv.subtypeEquivRight hzero)
      root_eq := fun x => (hw x).1
      coroot_eq := fun x => (hw x).2 }
  let C := Φ.base
  let q : SplitPinning (BL.obj D) :=
    { isConnectedReductive := hDL
      torus := SL
      inclusion := fL
      isSplitTorus := hSL
      isMaximalTorus := hfL
      rootIndex := K
      rootDatum := Q
      isRootDatum := hQ
      isReduced := hQred
      base := C
      pinning := RootPinning.ofSplitMaximalTorus hDL hSL fL hfL Q hQ C }
  have hchain (x : K) : x ∈ C.support ↔ (Φ.indexEquiv x).val ∈ Set.range chain := by
    rw [Φ.mem_base_support, ← hsimple]
    exact ⟨fun hx => ⟨hx, (hνroot _).symm.trans (Φ.root'_index x)⟩, And.left⟩
  let numberMap (x : C.support) : Set.range chain :=
    ⟨(Φ.indexEquiv x.val).val, (hchain x.val).mp x.property⟩
  have hnumber : Function.Bijective numberMap := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply Φ.indexEquiv.injective
      apply Subtype.ext
      exact congrArg (fun x : Set.range chain => x.val) he
    · rintro ⟨x, t, rfl⟩
      have hx := (hsimple (chain t)).mpr (Set.mem_range_self t)
      let y := Φ.indexEquiv.symm ⟨chain t, (hνroot _).trans hx.2⟩
      have hy : Φ.indexEquiv y = ⟨chain t, (hνroot _).trans hx.2⟩ :=
        Φ.indexEquiv.apply_symm_apply _
      refine ⟨⟨y, (hchain y).mpr ?_⟩, ?_⟩
      · rw [hy]
        exact Set.mem_range_self t
      · apply Subtype.ext
        exact congrArg (fun x : {i : J // P.root' i ν = 0} => x.val) hy
  let chainEquiv := Equiv.ofInjective chain (cartanA4_chain_injective P chain hcart)
  let e : C.support ≃ Fin 4 := (Equiv.ofBijective numberMap hnumber).trans chainEquiv.symm
  have he (x : C.support) : (Φ.indexEquiv x.val).val = chain (e x) :=
    (congrArg (fun y : Set.range chain => y.val) (chainEquiv.apply_symm_apply (numberMap x))).symm
  have htop := splitSimplyConnectedCorootSpan L (BL.obj D) hscDL SL hSL fL hfL K Q hQ hQred
  have hspan : Submodule.span ℤ (Set.range fun x : C.support => Q.coroot x.val) = ⊤ := by
    have hr : Set.range (fun x : C.support => Q.coroot x.val) = Q.coroot '' (C.support : Set K) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hr, C.span_coroot_support, htop]
  have hImage : (RealTorusSpace.cocharacterMapInt θL) ''
      Set.range (fun x : C.support => Q.coroot x.val) = Set.range (fun t => P.coroot (chain t)) := by
    rw [← Set.range_comp']
    change Set.range (fun x : C.support => Φ.coweightMap (Q.coroot x.val)) = _
    simp_rw [Φ.coroot_eq, he]
    exact e.surjective.range_comp (fun t => P.coroot (chain t))
  have hcochar : LinearMap.range (RealTorusSpace.cocharacterMapInt θL) =
      Submodule.span ℤ (Set.range fun τ : L ≃ₐ[F] L => P.coroot (hP.galoisRootIndexEquiv F L i τ a)) := by
    rw [← Submodule.map_top, ← hspan, Submodule.map_span, hImage,
      span_quintic (fun t => P.coroot (r t)) hc0 s hs, hcRange]
  have hCartanL (x y : q.base.support) : q.rootDatum.pairing x.val y.val =
      CartanMatrix.A 4 (e x) (e y) :=
    (Φ.pairing_eq x.val y.val).trans (by rw [he x, he y, hcart])
  obtain ⟨dD⟩ := titsIndexExistence F D hscD.isSemisimple
  obtain ⟨eD, hCartanD⟩ := exists_typeA_titsNumbering_of_splitPinning dD q e hCartanL
  have hstep (x y : Fin 4) (hne : CartanMatrix.A 4 x y ≠ 0) :
      dD.CartanConnected (eD.symm x) (eD.symm y) := by
    apply dD.cartanConnected_of_cartan_ne_zero
    simpa only [hCartanD, eD.apply_symm_apply] using hne
  have hconn (x : Fin 4) : dD.CartanConnected (eD.symm 0) (eD.symm x) := by
    have h01 := hstep 0 1 (by decide)
    have h12 := hstep 1 2 (by decide)
    have h23 := hstep 2 3 (by decide)
    fin_cases x
    · exact dD.cartanConnected_refl _
    · exact h01
    · exact TitsIndexData.CartanConnected.trans dD h01 h12
    · exact TitsIndexData.CartanConnected.trans dD h01
        (TitsIndexData.CartanConnected.trans dD h12 h23)
  have hAbs : IsAbsolutelyAlmostSimple D :=
    isAbsolutelyAlmostSimple_of_connectedCartan hscD dD (eD.symm 0) (fun x => by
      obtain ⟨y, rfl⟩ := eD.symm.surjective x
      exact hconn y)
  refine ⟨D, d ≫ h, hd.1.comp hh, S, θ, f, hDf, hscD, hAbs, hf, hSL, hθ,
    ?_, ?_, hcochar, dD, eD, hCartanD⟩
  · rw [← Category.assoc, ← hsq, Category.assoc, hti]
  · intro V g x hg hx
    exact Dynamic.range_comp_isNormalizedBy_of_isNormal d h hd.isNormal V g x (hcont V hg) hx

/-- Each root orbit of an anisotropic maximal torus split by a quintic Galois extension
in a simply connected group with symmetric root datum determines a simply connected closed
subgroup of absolute type `A₄`. Its compatible maximal torus has cocharacter image equal to
the integral span of the orbit coroots. -/
def AnisotropicQuinticRootSubgroupStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Module.finrank F L = 5 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSimplyConnected G →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.X.hom]
        (i : T.toGrp ⟶ G), IsMaximalTorus i → IsAnisotropic T.toGrp →
        IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
        ∀ (J : Type u) [Finite J]
          (P : RootDatum J
            (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
            (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)))
          [P.IsReduced]
          (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
            ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P),
          (∀ x y, P.pairing x y = P.pairing y x) → ∀ a : J,
            ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (j : D ⟶ G) (hj : IsClosedSubgroup j)
              (S : CommGroupScheme (Spec (CommRingCat.of F))) (θ : S ⟶ T) (f : S.toGrp ⟶ D),
              haveI := hj.isAffineHom
              ∃ (_ : LocallyOfFiniteType D.X.hom),
                IsSimplyConnected D ∧ IsAbsolutelyAlmostSimple D ∧ IsMaximalTorus f ∧
                IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp ∧
                IsClosedSubgroup (CommGroupScheme.groupHom θ) ∧
                f ≫ j = CommGroupScheme.groupHom θ ≫ i ∧
                (SubgroupFunctor.range j).IsNormalizedBy (SubgroupFunctor.range i) ∧
                LinearMap.range (RealTorusSpace.cocharacterMapInt
                  ((CommGroupScheme.baseChange (algebraBaseMap F L)).map θ)) =
                    Submodule.span ℤ (Set.range fun τ : L ≃ₐ[F] L =>
                      P.coroot (hP.galoisRootIndexEquiv F L i τ a)) ∧
                ∃ (d : TitsIndexData D) (e : d.Vertex ≃ Fin 4),
                  ∀ x y, d.cartan x y = CartanMatrix.A 4 (e x) (e y)

theorem anisotropicQuinticRootSubgroup : AnisotropicQuinticRootSubgroupStatement.{u} := by
  intro F L _ _ _ _ _ hL G _ _ hsc T _ i hi hA hT J _ P _ hP hsym a
  exact hP.exists_quinticRootOrbit_typeA4Subgroup F L hL hsc i hi hA hT hsym a

end Langlands.GroupScheme
