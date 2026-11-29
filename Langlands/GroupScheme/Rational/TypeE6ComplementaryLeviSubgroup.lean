import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Dynamic.PresentationComparison
import Langlands.GroupScheme.FieldCentralizerRepresentabilityProof
import Langlands.GroupScheme.Rational.DominantWeightTriangularity
import Langlands.GroupScheme.Rational.DynamicLeviParabolicTransfer
import Langlands.GroupScheme.Rational.SpanningCocharactersSplitMaximalTorus
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.TypeE6ComplementaryLeviPinning
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.RootDatumFieldComparison
import Langlands.GroupScheme.Reductive.TitsIndexStarProof
import Langlands.GroupScheme.Torus.MaximalSeparableConjugacyProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeSplitCriterion
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # The complementary A₂ subgroup of a descended E₆ Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.CartanE6Root Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

/-- Send a cocharacter of the maximal split torus to the torus of the absolute pinning. -/
def TitsIndexData.absoluteCocharacter
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    (ν : cocharacterLattice d.splitTorus) : cocharacterLattice d.pinning.toSplitPinning.torus :=
  cocharacterLattice.baseChange (algebraBaseMap k (SeparableClosure k)) _ (ν ≫ d.torusMap)

/-- Pairing with a root on the absolute torus agrees with pairing with its restriction
on the maximal split torus. -/
theorem TitsIndexData.root'_absoluteCocharacter
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    (ν : cocharacterLattice d.splitTorus) (r : d.pinning.rootIndex) :
    d.pinning.rootDatum.root' r (d.absoluteCocharacter ν) =
      latticePairing d.splitTorus (d.rootRestriction r) ν := by
  change d.pinning.rootDatum.toLinearMap (d.pinning.rootDatum.root r) (d.absoluteCocharacter ν) = _
  rw [d.pinning.isRootDatum.1, TitsIndexData.absoluteCocharacter,
    FaceSimpleRootRestriction.latticePairing_baseChange_comp, ← TitsIndexStarProof.baseChange_rootRestriction d,
    latticePairing_baseChange]

private theorem TitsIndexData.baseChange_splitInclusion_cocharacter
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    (ν : cocharacterLattice d.splitTorus) :
    Dynamic.baseChangeCocharacter (algebraBaseMap k (SeparableClosure k))
      (CommGroupScheme.groupHom ν ≫ d.splitInclusion) =
        CommGroupScheme.groupHom (d.absoluteCocharacter ν) ≫ d.pinning.toSplitPinning.inclusion := by
  have h : CommGroupScheme.groupHom (ν ≫ d.torusMap) ≫ d.pinning.inclusion =
      CommGroupScheme.groupHom ν ≫ d.splitInclusion := by
    change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom d.torusMap) ≫
      d.pinning.inclusion = _
    rw [Category.assoc, d.square]
  rw [← h, Dynamic.baseChangeCocharacter_comp_hom]
  rfl

private theorem SplitPinning.dynamicCentralizer_le_of_simple_pairing_zero
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (ν ζ : cocharacterLattice p.torus)
    (hν : ∀ a : p.base.support, 0 ≤ p.rootDatum.root' a.val ν)
    (hζ : ∀ a : p.base.support, p.rootDatum.root' a.val ν = 0 → p.rootDatum.root' a.val ζ = 0) :
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion) ≤
      Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ p.inclusion) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected p.isSplitTorus
  intro α hα hzero
  rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hα
  obtain ⟨r, rfl⟩ := hα
  rw [← p.isRootDatum.1] at hzero ⊢
  let P := p.rootDatum
  let f := P.toLinearMap.flip ν
  let g := P.toLinearMap.flip ζ
  have hspan := coroot_span_zero_eq_span_simple P.flip p.base.flip f
    (fun i hi => hν ⟨i, hi⟩)
  have hr : P.root r ∈
      Submodule.span ℤ (P.flip.coroot '' {i | i ∈ p.base.flip.support ∧ f (P.flip.coroot i) = 0}) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨r, hzero, rfl⟩
  have hle : Submodule.span ℤ (P.flip.coroot '' {i | i ∈ p.base.flip.support ∧ f (P.flip.coroot i) = 0})
      ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact hζ ⟨a, ha.1⟩ ha.2
  exact hle hr

private theorem SplitPinning.cocharacter_eq_of_simple_pairings
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (hG : IsSimplyConnected G)
    {ν ζ : cocharacterLattice p.torus}
    (h : ∀ a : p.base.support, p.rootDatum.root' a.val ν = p.rootDatum.root' a.val ζ) : ν = ζ := by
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

private theorem exists_numbered_pinning_of_split
    {k E : Type u} [Field k] [Field E] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hsplit : HasSplitMaximalTorus G)
    (q : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k E)).obj G))
    {n : ℕ} (e : q.base.support ≃ Fin n) (C : Matrix (Fin n) (Fin n) ℤ)
    (hC : ∀ a b, q.rootDatum.pairing a.val b.val = C (e a) (e b)) :
    ∃ (p : SplitPinning G) (f : p.base.support ≃ Fin n),
      ∀ a b, p.rootDatum.pairing a.val b.val = C (f a) (f b) := by
  classical
  let b := algebraBaseMap k E
  let B := GroupScheme.baseChange b
  obtain ⟨T, t, hT, ht⟩ := hsplit
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence k G hG T hT t ht
  let : Finite J := hJ
  let : Smooth G.X.hom := hG.smooth
  let htE := (maximalTorusBaseChange k E G T t ht.1 ht.2.1).mp ht
  let hPE := hP.baseChange (K := E) G T hT t
  obtain ⟨a⟩ := nonempty_rootDatumEquiv_of_iso q.isConnectedReductive q.isConnectedReductive
    (hT.baseChange b) q.isSplitTorus htE q.isMaximalTorus (Iso.refl (B.obj G)) hPE q.isRootDatum
  let v := a.comp (SplitRootDatum.baseChangeEquiv b T hT P)
  let base := q.base.map v.symm
  let p : SplitPinning G :=
    { isConnectedReductive := hG
      torus := T
      inclusion := t
      isSplitTorus := hT
      isMaximalTorus := ht
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := base
      pinning := RootPinning.ofSplitMaximalTorus hG hT t ht P hP base }
  let w := q.base.supportMapEquiv v.symm
  refine ⟨p, w.symm.trans e, fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := w.surjective a
  obtain ⟨b, rfl⟩ := w.surjective b
  change P.pairing (v.indexEquiv.symm a.val) (v.indexEquiv.symm b.val) =
    C (e (w.symm (w a))) (e (w.symm (w b)))
  rw [w.symm_apply_apply, w.symm_apply_apply, ← hC a b]
  exact v.symm.toHom.pairing

section DescendedLevi

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "GK" => Functor.obj B G
local notation "E" => SeparableClosure K
local notation "b" => algebraBaseMap K (SeparableClosure K)
local notation "X" => GroupScheme.baseChange b
local notation "GE" => Functor.obj X GK

/-- The complementary derived centralizer of a descended two-chain Levi is simply
connected. The rational cocharacters at the two omitted vertices split it over `K`. -/
theorem TitsIndexData.exists_complementaryTypeA2_of_conjugateLevi
    (d : TitsIndexData (GK)) (e : d.Vertex ≃ Fin 6) (hG : IsSimplyConnected G)
    (hE : ∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c))
    (i : H ⟶ G) (hi : IsClosedSubgroup i) (hH : IsConnectedReductive H)
    (ν ν₁ ν₃ : cocharacterLattice d.splitTorus) (m m₁ m₃ : ℤ)
    (hm : 0 < m) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hν : ∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν) =
      if e a ∈ shortArmAndCenter then m else 0)
    (hν₁ : ∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν₁) =
      if e a = 1 then m₁ else 0)
    (hν₃ : ∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν₃) =
      if e a = 3 then m₃ else 0)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (GK).X)
    (hg : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.splitInclusion)).IsRepresentedBy
      ((B).map i ≫ ((GK).innerIso g).inv)) :
    ∃ (A : GroupScheme (Spec (CommRingCat.of F))) (l : A ⟶ G) (hl : IsClosedSubgroup l),
      haveI := hl.isAffineHom
      IsSimplyConnected A ∧
        ∃ (q : SplitPinning ((B).obj A)) (f : q.base.support ≃ Fin 2),
          ∀ a c, q.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (f a) (f c) := by
  let p := d.pinning.toSplitPinning
  let h := (GK).innerIso g
  let j := (X).map ((B).map i ≫ h.inv)
  have hj : (Dynamic.centralizer (CommGroupScheme.groupHom (d.absoluteCocharacter ν) ≫
      p.inclusion)).IsRepresentedBy j := by
    rw [← d.baseChange_splitInclusion_cocharacter ν, Dynamic.centralizer_baseChange]
    exact hg.baseChange b
  have hdom (a : p.base.support) : 0 ≤ p.rootDatum.root' a.val (d.absoluteCocharacter ν) := by
    change 0 ≤ d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν)
    rw [hν a]
    split <;> omega
  let : IsAffineHom H.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType H.X.hom := hi.locallyOfFiniteType
  obtain ⟨D, d₀, hDaff, hDfin, hd₀⟩ := derivedSubgroupRepresentability F H
  let : IsAffineHom D.X.hom := hDaff
  let : LocallyOfFiniteType D.X.hom := hDfin
  let hD := (derivedSubgroupSemisimple F H D d₀ hH hd₀).isConnectedReductive
  let : Smooth D.X.hom := hD.smooth
  obtain ⟨T, t, ht⟩ := maximalTorusExistence F D
  let D_E := (X).obj ((B).obj D)
  let hD_K := connectedReductiveFieldExtensionStatement F K D hD
  let hD_E := connectedReductiveFieldExtensionStatement K E ((B).obj D) hD_K
  let : Smooth ((B).obj D).X.hom := hD_K.smooth
  let : Smooth D_E.X.hom := hD_E.smooth
  let T_K := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  let T_E := (CommGroupScheme.baseChange b).obj T_K
  let tK : T_K.toGrp ⟶ (B).obj D := (B).map t
  let tE : T_E.toGrp ⟶ D_E := (X).map tK
  have htK : IsMaximalTorus tK := (maximalTorusBaseChange F K D T t ht.1 ht.2.1).mp ht
  have htE : IsMaximalTorus tE :=
    (maximalTorusBaseChange K E ((B).obj D) T_K tK htK.1 htK.2.1).mp htK
  let dE := (X).map ((B).map d₀)
  have hdK := hd₀.baseChange_of_eq (algebraBaseMap F K)
    (derivedSubgroup_baseChange_eq_of_field (algebraBaseMap F K) H)
  have hdE : IsDerivedSubgroup dE :=
    hdK.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b ((B).obj H))
  obtain ⟨⟨R⟩, _⟩ := p.standardLeviDerivedPinning (d.absoluteCocharacter ν) hdom j hj dE hdE
  obtain ⟨x, hx⟩ := (maximalTorusSeparableConjugacy E D_E T_E _ tE R.pinning.inclusion
    htE R.pinning.isMaximalTorus).2 inferInstance
  let r := tE ≫ (D_E.innerIso x).hom
  have hr : (SubgroupFunctor.range R.pinning.inclusion).IsRepresentedBy r :=
    ⟨IsClosedSubgroup.mono_overHom (htE.2.1.comp_iso (D_E.innerIso x)), hx⟩
  have hR : (SubgroupFunctor.range R.pinning.inclusion).IsRepresentedBy R.pinning.inclusion :=
    ⟨IsClosedSubgroup.mono_overHom R.pinning.isMaximalTorus.2.1, rfl⟩
  let u := hr.isoOfIsRepresentedBy hR
  have hu : u.hom ≫ R.pinning.inclusion = tE ≫ (D_E.innerIso x).hom :=
    hr.isoOfIsRepresentedBy_hom_comp hR
  let jD := dE ≫ j
  let xG := x ≫ jD.hom.hom
  let f := ((X).mapIso h).symm ≪≫ (GE).innerIso xG
  have hxG : xG ∈ (Dynamic.centralizer (CommGroupScheme.groupHom (d.absoluteCocharacter ν) ≫
      p.inclusion)).carrier (Over.mk (𝟙 (Spec (CommRingCat.of E)))) := by
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨x ≫ dE.hom.hom, by
      simp only [xG, jD, Grp.comp_hom_hom, Category.assoc]⟩
  have halign : (tE ≫ jD) ≫ ((GE).innerIso xG).hom =
      u.hom ≫ R.pinning.inclusion ≫ jD := by
    rw [Category.assoc, ← innerIso_hom_comp, ← Category.assoc, ← hu, Category.assoc]
  let a := t ≫ d₀ ≫ i
  have ha : (X).map ((B).map a) ≫ f.hom = u.hom ≫ R.pinning.inclusion ≫ dE ≫ j := by
    simpa only [tE, tK, a, f, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, jD, j, dE,
      Functor.map_comp, Category.assoc] using halign
  obtain ⟨C, c, hc, hcClosed⟩ := fieldCentralizerRepresentability F T G
    ht.1.isRelativeTorus.isAffineHom a
  have hcK : (torusCentralizer (T := T_K) ((B).map a)).IsRepresentedBy ((B).map c) := by
    rw [torusCentralizer_baseChange]
    exact hc.baseChange (algebraBaseMap F K)
  have hcE : (torusCentralizer (T := T_E) ((X).map ((B).map a))).IsRepresentedBy
      ((X).map ((B).map c)) := by
    exact (torusCentralizer_baseChange (T := T_K) b ((B).map a)).symm ▸ hcK.baseChange b
  have hcE' : (torusCentralizer (R.pinning.inclusion ≫ dE ≫ j)).IsRepresentedBy
      ((X).map ((B).map c) ≫ f.hom) := hcE.torusCentralizer_of_iso_square u f ha
  let hG_K := isSimplyConnectedFieldExtension F K G hG
  let hG_E := isSimplyConnectedFieldExtension K E (GK) hG_K
  let : IsAffineHom C.X.hom := hcClosed.isAffineHom
  let : LocallyOfFiniteType C.X.hom := hcClosed.locallyOfFiniteType
  obtain ⟨A, l, hAaff, hAfin, hl⟩ := derivedSubgroupRepresentability F C
  let : IsAffineHom A.X.hom := hAaff
  let : LocallyOfFiniteType A.X.hom := hAfin
  have hlK := hl.baseChange_of_eq (algebraBaseMap F K)
    (derivedSubgroup_baseChange_eq_of_field (algebraBaseMap F K) C)
  have hlE := hlK.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b ((B).obj C))
  obtain ⟨hA_E, ⟨Q⟩⟩ := p.exists_complementaryLeviPinning e hE hG_E
    (d.absoluteCocharacter ν) m hm hν j dE hj hdE R _ _ hcE' hlE
  have hA_K := (isSimplyConnected_fieldExtension_iff (K := E) ((B).obj A)).mp hA_E
  have hA := (isSimplyConnected_fieldExtension_iff (K := K) A).mp hA_K
  let : Smooth ((B).obj A).X.hom := hA_K.isSemisimple.isConnectedReductive.smooth
  let zK (z : cocharacterLattice d.splitTorus) := (CommGroupScheme.groupHom z ≫ d.splitInclusion) ≫ h.hom
  have hscalar : ∀ (z : cocharacterLattice d.splitTorus) (v : Fin 6), v ∈ shortArmAndCenter →
      ∀ (n : ℤ), (∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter z) =
        if e a = v then n else 0) → ∀ (eta : cocharacterLattice Q.pinning.torus),
      (∀ a : p.base.support, p.rootDatum.root' a.val (eta ≫ Q.torusMap) =
        if e a = v then 1 else 0) →
      Dynamic.baseChangeCocharacter b (zK z) =
        CommGroupScheme.groupHom (n • eta) ≫ Q.pinning.inclusion ≫ (X).map ((B).map (l ≫ c)) := by
    intro z v hv n hz eta hEta
    have hle := p.dynamicCentralizer_le_of_simple_pairing_zero (d.absoluteCocharacter ν)
      (d.absoluteCocharacter z) hdom (fun a ha => by
        change d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν) = 0 at ha
        change d.pinning.rootDatum.root' a.val (d.absoluteCocharacter z) = 0
        rw [hν a] at ha
        have hnot : e a ≠ v := fun he =>
          hm.ne' (by simpa only [ite_eq_left (he.symm ▸ hv)] using ha)
        rw [hz a, ite_eq_right hnot])
    have hfix := Dynamic.comp_innerIso_hom_of_mem_centralizer _ (hle _ hxG)
    have heq : d.absoluteCocharacter z = (n • eta) ≫ Q.torusMap := by
      apply p.cocharacter_eq_of_simple_pairings hG_E
      intro a
      change _ = p.rootDatum.root' a.val (RealTorusSpace.cocharacterMapInt Q.torusMap (n • eta))
      rw [map_zsmul, map_zsmul, smul_eq_mul]
      change d.pinning.rootDatum.root' a.val (d.absoluteCocharacter z) =
        n * p.rootDatum.root' a.val (eta ≫ Q.torusMap)
      rw [hz a, hEta a]
      split <;> simp
    apply (cancel_mono f.hom).mp
    calc
      Dynamic.baseChangeCocharacter b (zK z) ≫ f.hom =
          (CommGroupScheme.groupHom (d.absoluteCocharacter z) ≫ p.inclusion) ≫
            ((GE).innerIso xG).hom := by
        change Dynamic.baseChangeCocharacter b
          ((CommGroupScheme.groupHom z ≫ d.splitInclusion) ≫ h.hom) ≫ f.hom = _
        rw [Dynamic.baseChangeCocharacter_comp_hom, d.baseChange_splitInclusion_cocharacter]
        change (_ ≫ ((X).mapIso h).hom) ≫ ((X).mapIso h).inv ≫ _ = _
        simp only [p, Category.assoc, Iso.hom_inv_id_assoc]
      _ = CommGroupScheme.groupHom (d.absoluteCocharacter z) ≫ p.inclusion := hfix
      _ = _ := by
        rw [heq]
        change (CommGroupScheme.groupHom (n • eta) ≫ CommGroupScheme.groupHom Q.torusMap) ≫
          p.inclusion = _
        rw [Category.assoc, Q.square]
        simp only [Functor.map_comp, Category.assoc]
  have hcl : IsClosedSubgroup (l ≫ c) := hl.1.comp hcClosed
  have hComm (U : Over (Spec (CommRingCat.of K))) (x y : U ⟶ (Gm (Spec (CommRingCat.of K))).X) :
      Commute (x ≫ (zK ν₁).hom.hom) (y ≫ (zK ν₃).hom.hom) := by
    have h₀ := commute_of_isCommMonObj (M := d.splitTorus.toGrp)
      (CommGroupScheme.groupHom ν₁) (CommGroupScheme.groupHom ν₃) U x y
    have hmap := congrArg (fun z => z ≫ (d.splitInclusion ≫ h.hom).hom.hom) h₀.eq
    apply (commute_iff_eq _ _).mpr
    simpa only [zK, MonObj.mul_comp, Grp.comp_hom_hom, Category.assoc] using hmap
  have hsplit : HasSplitMaximalTorus ((B).obj A) :=
    hasSplitMaximalTorus_of_two_spanning_cocharacters_in_subgroup
      (k := K) («E» := E) (G := GK) (H := (B).obj A)
      ((B).map (l ≫ c)) (hcl.baseChange (algebraBaseMap F K)) (zK ν₁) (zK ν₃) hComm
      Q.pinning.torus Q.pinning.inclusion Q.pinning.isSplitTorus Q.pinning.isMaximalTorus
      Q.shortArmCoweight Q.centerCoweight Q.span_eq m₁ m₃ hm₁.ne' hm₃.ne'
      (hscalar ν₁ 1 (by decide) m₁ hν₁ Q.shortArmCoweight Q.shortArm_pairing)
      (hscalar ν₃ 3 (by decide) m₃ hν₃ Q.centerCoweight Q.center_pairing)
  exact ⟨A, l ≫ c, hcl, hA, exists_numbered_pinning_of_split (k := K) («E» := E)
    hA_K.isSemisimple.isConnectedReductive hsplit Q.pinning Q.numbering (CartanMatrix.A 2)
    Q.cartan_eq⟩

end DescendedLevi

/-- A descended two-chain Levi and rational cocharacters at the two omitted vertices
give a closed simply connected subgroup with a split A₂ pinning over the extension. -/
def TypeE6ComplementaryLeviSubgroupStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    let GK := B.obj G
    ∀ (d : TitsIndexData GK) (e : d.Vertex ≃ Fin 6), IsSimplyConnected G →
    (∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c)) →
    ∀ (i : H ⟶ G), IsClosedSubgroup i → IsConnectedReductive H →
    ∀ (ν ν₁ ν₃ : cocharacterLattice d.splitTorus) (m m₁ m₃ : ℤ), 0 < m → 0 < m₁ → 0 < m₃ →
    (∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν) =
      if e a ∈ shortArmAndCenter then m else 0) →
    (∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν₁) =
      if e a = 1 then m₁ else 0) →
    (∀ a : d.Vertex, d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν₃) =
      if e a = 3 then m₃ else 0) →
    ∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ GK.X),
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.splitInclusion)).IsRepresentedBy
      (B.map i ≫ (GK.innerIso g).inv) →
    ∃ (A : GroupScheme (Spec (CommRingCat.of F))) (l : A ⟶ G) (hl : IsClosedSubgroup l),
      haveI := hl.isAffineHom
      IsSimplyConnected A ∧
        ∃ (q : SplitPinning (B.obj A)) (f : q.base.support ≃ Fin 2),
          ∀ a c, q.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (f a) (f c)

theorem typeE6ComplementaryLeviSubgroup : TypeE6ComplementaryLeviSubgroupStatement.{u} := by
  intro F K _ _ _ G H _ _
  dsimp only
  intro d
  exact d.exists_complementaryTypeA2_of_conjugateLevi

end Langlands.GroupScheme
