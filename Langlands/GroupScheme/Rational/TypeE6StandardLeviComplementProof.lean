import Langlands.GroupScheme.Rational.TypeE6ComplementaryLeviSubgroup
import Langlands.GroupScheme.Rational.TypeE6ComplementaryLeviCommutation
import Langlands.GroupScheme.Rational.TitsIndexSplitPinningCartan
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductReduction
import Langlands.GroupScheme.CentralIsogeny.FpqcReflectionHelpers
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof

/-! # The standard Levi complement statement for type E₆ -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

/-- Flat surjective base change detects that the images of two homomorphisms commute on
every test scheme. -/
theorem commute_of_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) [Surjective b] [Flat b]
    {G H A : GroupScheme S} (h : H ⟶ G) (a : A ⟶ G)
    (hc : ∀ (T : Over S') (x : T ⟶ ((GroupScheme.baseChange b).obj H).X)
      (y : T ⟶ ((GroupScheme.baseChange b).obj A).X),
      Commute (x ≫ ((GroupScheme.baseChange b).map h).hom.hom)
        (y ≫ ((GroupScheme.baseChange b).map a).hom.hom))
    (T : Over S) (x : T ⟶ H.X) (y : T ⟶ A.X) :
    Commute (x ≫ h.hom.hom) (y ≫ a.hom.hom) := by
  apply (commute_iff_eq _ _).mpr
  let V : Over S' := (Over.pullback b).obj T
  let q : (Over.map b).obj V ⟶ T :=
    Over.homMk (pullback.fst T.hom b) pullback.condition
  have hq : Epi q.left := by
    change Epi (pullback.fst T.hom b)
    exact Flat.epi_of_flat_of_surjective _
  let x' : V ⟶ ((GroupScheme.baseChange b).obj H).X :=
    (baseChangePointsEquiv b H V).symm (q ≫ x)
  let y' : V ⟶ ((GroupScheme.baseChange b).obj A).X :=
    (baseChangePointsEquiv b A V).symm (q ≫ y)
  have hc' := congrArg (baseChangePointsEquiv b G V) (hc V x' y').eq
  have hp : q ≫ ((x ≫ h.hom.hom) * (y ≫ a.hom.hom)) =
      q ≫ ((y ≫ a.hom.hom) * (x ≫ h.hom.hom)) := by
    simpa only [map_mul, baseChangePointsEquiv_comp, x', y', MulEquiv.apply_symm_apply,
      MonObj.comp_mul, Category.assoc] using hc'
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact congrArg (fun z => z.left) hp

private theorem TitsIndexData.baseChange_splitInclusion_cocharacter'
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

/-- The vertices `0, 2, 4, 5` of the `E₆` diagram off the short arm and the centre, numbered
as two chains `0 — 2` and `4 — 5`. -/
private def longArmVertex (x : Fin 2 × Fin 2) : Fin 6 :=
  if x.1 = 0 then (if x.2 = 0 then 0 else 2) else (if x.2 = 0 then 4 else 5)

private theorem longArmVertex_not_mem (x : Fin 2 × Fin 2) :
    longArmVertex x ∉ shortArmAndCenter := by
  revert x
  decide

private def longArmEquiv : Fin 2 × Fin 2 ≃ {i : Fin 6 // i ∉ shortArmAndCenter} :=
  Equiv.ofBijective (fun x => ⟨longArmVertex x, longArmVertex_not_mem x⟩) (by decide)

private theorem longArm_cartan (x y : Fin 2 × Fin 2) :
    CartanMatrix.E 6 (longArmEquiv x).val (longArmEquiv y).val =
      if x.1 = y.1 then CartanMatrix.A 2 x.2 y.2 else 0 := by
  revert x y
  decide

section Main

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K]
  {G C₁ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "GK" => Functor.obj B G
local notation "E" => SeparableClosure K
local notation "b" => algebraBaseMap K (SeparableClosure K)
local notation "X" => GroupScheme.baseChange b
local notation "GE" => Functor.obj X GK

/-- The type `E₆` case of the standard Levi complement: let `c₁ : C₁ ⟶ G` be a closed connected
reductive subgroup whose base change to `K` is the centralizer of a cocharacter `ν` of the
maximal split torus pairing positively with the simple roots `1` and `3` and trivially with the
others. The derived subgroup `H` of `C₁` and the derived subgroup `A` of the centralizer of a
maximal torus of `H` are closed simply connected subgroups of `G` whose points commute, every
closed subgroup containing both contains `C₁`, and both have Dynkin diagrams that are disjoint
unions of copies of `A₂`. -/
theorem TitsIndexData.exists_standardLeviComplement_typeE6
    (d : TitsIndexData (GK)) (e : d.Vertex ≃ Fin 6) (hG : IsSimplyConnected G)
    (hE : ∀ a c, d.cartan a c = CartanMatrix.E 6 (e a) (e c))
    (c₁ : C₁ ⟶ G) (hc₁ : IsClosedSubgroup c₁) (hC₁ : IsConnectedReductive C₁)
    (ν : cocharacterLattice d.splitTorus) (m : ℤ) (hm : 0 < m)
    (hν : ∀ a : d.Vertex, latticePairing d.splitTorus (d.rootRestriction a.val) ν =
      if e a ∈ shortArmAndCenter then m else 0)
    (hrep : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.splitInclusion)).IsRepresentedBy
      ((B).map c₁)) :
    ∃ (H A : GroupScheme (Spec (CommRingCat.of F))) (h : H ⟶ G) (a : A ⟶ G)
      (hh : IsClosedSubgroup h) (ha : IsClosedSubgroup a),
      IsSimplyConnected H ∧ IsSimplyConnected A ∧
      (∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ H.X) (y : T ⟶ A.X),
        Commute (x ≫ h.hom.hom) (y ≫ a.hom.hom)) ∧
      (∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsClosedSubgroup i →
        (∃ h' : H ⟶ D, h' ≫ i = h) → (∃ a' : A ⟶ D, a' ≫ i = a) →
          ∃ c' : C₁ ⟶ D, c' ≫ i = c₁) ∧
      (haveI := hh.isAffineHom
       haveI := hh.locallyOfFiniteType
       ∃ (dH : TitsIndexData H) (J : Type u), dH.IsTypeA2Power J) ∧
      (haveI := ha.isAffineHom
       haveI := ha.locallyOfFiniteType
       ∃ (dA : TitsIndexData A) (J : Type u), dA.IsTypeA2Power J) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : IsAlgClosed E := IsSepClosed.isAlgClosed_of_perfectField E
  obtain ⟨hsF, hfF, hqF⟩ := fieldExtension_fpqc F K
  obtain ⟨hsK, hfK, hqK⟩ := fieldExtension_fpqc K E
  have : Surjective (algebraBaseMap F K) := hsF
  have : Flat (algebraBaseMap F K) := hfF
  have : QuasiCompact (algebraBaseMap F K) := hqF
  have : Surjective b := hsK
  have : Flat b := hfK
  have : QuasiCompact b := hqK
  let p := d.pinning.toSplitPinning
  have hν' (a : d.Vertex) : d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν) =
      if e a ∈ shortArmAndCenter then m else 0 :=
    (d.root'_absoluteCocharacter ν a.val).trans (hν a)
  let j := (X).map ((B).map c₁)
  have hj : (Dynamic.centralizer (CommGroupScheme.groupHom (d.absoluteCocharacter ν) ≫
      p.inclusion)).IsRepresentedBy j := by
    rw [← d.baseChange_splitInclusion_cocharacter' ν, Dynamic.centralizer_baseChange]
    exact hrep.baseChange b
  have hdom (a : p.base.support) : 0 ≤ p.rootDatum.root' a.val (d.absoluteCocharacter ν) := by
    change 0 ≤ d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν)
    rw [hν' a]
    split <;> omega
  let : IsAffineHom C₁.X.hom := hc₁.isAffineHom
  let : LocallyOfFiniteType C₁.X.hom := hc₁.locallyOfFiniteType
  obtain ⟨D, d₀, hDaff, hDfin, hd₀⟩ := derivedSubgroupRepresentability F C₁
  let : IsAffineHom D.X.hom := hDaff
  let : LocallyOfFiniteType D.X.hom := hDfin
  have hDss := derivedSubgroupSemisimple F C₁ D d₀ hC₁ hd₀
  let hD := hDss.isConnectedReductive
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
    (derivedSubgroup_baseChange_eq_of_field (algebraBaseMap F K) C₁)
  have hdE : IsDerivedSubgroup dE :=
    hdK.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b ((B).obj C₁))
  obtain ⟨⟨R, hRface, -⟩, hscD⟩ :=
    p.standardLeviDerivedPinning_with_face (d.absoluteCocharacter ν) hdom j hj dE hdE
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
  have halign : (tE ≫ jD) ≫ ((GE).innerIso xG).hom =
      u.hom ≫ R.pinning.inclusion ≫ jD := by
    rw [Category.assoc, ← innerIso_hom_comp, ← Category.assoc, ← hu, Category.assoc]
  let f := (GE).innerIso xG
  let a := t ≫ d₀ ≫ c₁
  have ha : (X).map ((B).map a) ≫ f.hom = u.hom ≫ R.pinning.inclusion ≫ dE ≫ j := by
    simpa only [tE, tK, a, f, jD, j, dE, Functor.map_comp, Category.assoc] using halign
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
    (d.absoluteCocharacter ν) m hm hν' j dE hj hdE R _ _ hcE' hlE
  have hA_K := (isSimplyConnected_fieldExtension_iff (K := E) ((B).obj A)).mp hA_E
  have hA := (isSimplyConnected_fieldExtension_iff (K := K) A).mp hA_K
  have hD_Esc : IsSimplyConnected D_E := hscD hG_E
  have hD_Ksc := (isSimplyConnected_fieldExtension_iff (K := E) ((B).obj D)).mp hD_Esc
  have hDsc := (isSimplyConnected_fieldExtension_iff (K := K) D).mp hD_Ksc
  have hcl : IsClosedSubgroup (l ≫ c) := hl.1.comp hcClosed
  have hDcl : IsClosedSubgroup (d₀ ≫ c₁) := hd₀.1.comp hc₁
  -- Commutation over `E`, after undoing the conjugation by `xG`.
  have hcommE (U : Over (Spec (CommRingCat.of E))) (y₁ : U ⟶ D_E.X)
      (y₂ : U ⟶ ((X).obj ((B).obj A)).X) :
      Commute (y₁ ≫ jD.hom.hom) (y₂ ≫ ((X).map ((B).map l) ≫ (X).map ((B).map c)).hom.hom) := by
    have hmain := p.commute_derivedLevi_complementaryLevi e hE hG_E (d.absoluteCocharacter ν) m hm
      hν' j dE hj hdE R _ _ Q hRface hcE' hlE hA_E U (y₁ ≫ (D_E.innerIso x).hom.hom.hom) y₂
    have h₁ : (y₁ ≫ (D_E.innerIso x).hom.hom.hom) ≫ (dE ≫ j).hom.hom =
        (y₁ ≫ jD.hom.hom) ≫ ((GE).innerIso xG).hom.hom.hom := by
      change (y₁ ≫ (D_E.innerIso x).hom.hom.hom) ≫ jD.hom.hom = _
      have hcomp := congrArg (fun φ : D_E ⟶ GE => y₁ ≫ φ.hom.hom) (innerIso_hom_comp jD x)
      simp only [Grp.comp_hom_hom, Category.assoc] at hcomp ⊢
      exact hcomp
    have h₂ : y₂ ≫ ((X).map ((B).map l) ≫ (X).map ((B).map c) ≫ f.hom).hom.hom =
        (y₂ ≫ ((X).map ((B).map l) ≫ (X).map ((B).map c)).hom.hom) ≫
          ((GE).innerIso xG).hom.hom.hom := by
      simp only [f, Grp.comp_hom_hom, Category.assoc]
    rw [h₁, h₂, comp_innerIso_hom, comp_innerIso_hom] at hmain
    exact (Commute.conj_iff _).mp hmain
  have hcommK := commute_of_baseChange b ((B).map (d₀ ≫ c₁)) ((B).map (l ≫ c))
    (fun U y₁ y₂ => by
      have h := hcommE U y₁ y₂
      rwa [show jD = (X).map ((B).map (d₀ ≫ c₁)) by simp only [jD, dE, j, Functor.map_comp],
        show (X).map ((B).map l) ≫ (X).map ((B).map c) = (X).map ((B).map (l ≫ c)) by
          simp only [Functor.map_comp]] at h)
  have hcomm := commute_of_baseChange (algebraBaseMap F K) (d₀ ≫ c₁) (l ≫ c) hcommK
  -- Containment, proved over `E` and descended.
  have hcont (D' : GroupScheme (Spec (CommRingCat.of F))) (i : D' ⟶ G) (hi : IsClosedSubgroup i)
      (hh' : ∃ h' : D ⟶ D', h' ≫ i = d₀ ≫ c₁) (ha' : ∃ a' : A ⟶ D', a' ≫ i = l ≫ c) :
      ∃ c' : C₁ ⟶ D', c' ≫ i = c₁ := by
    obtain ⟨h', hh'⟩ := hh'
    obtain ⟨a', ha'⟩ := ha'
    have hiK : IsClosedSubgroup ((B).map i) := hi.baseChange (algebraBaseMap F K)
    have hiE : IsClosedSubgroup ((X).map ((B).map i)) := hiK.baseChange b
    have : Mono i.hom.hom := hi.mono_overHom
    have : Mono ((B).map i).hom.hom := hiK.mono_overHom
    let iE := (X).map ((B).map i)
    let D'E := (X).obj ((B).obj D')
    let hE' := (X).map ((B).map h')
    have hjD : jD = hE' ≫ iE := by
      simp only [jD, dE, j, hE', iE, ← Functor.map_comp, hh']
    have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range iE := by
      apply p.range_le_of_derivedLevi_complementaryLevi e hE hG_E (d.absoluteCocharacter ν) m hm
        hν' j dE hj hdE R _ _ Q iE hiE
      · change SubgroupFunctor.range jD ≤ _
        rw [hjD]
        exact SubgroupFunctor.range_comp_le _ _
      · have hxG : xG = (x ≫ hE'.hom.hom) ≫ iE.hom.hom := by
          simp only [xG, hjD, Grp.comp_hom_hom, Category.assoc]
        have hlc : (X).map ((B).map l) ≫ (X).map ((B).map c) ≫ f.hom =
            ((X).map ((B).map a') ≫ (D'E.innerIso (x ≫ hE'.hom.hom)).hom) ≫ iE := by
          rw [Category.assoc, innerIso_hom_comp, ← hxG]
          simp only [f, iE, ← Functor.map_comp_assoc, ← Functor.map_comp, ha']
        rw [hlc]
        exact SubgroupFunctor.range_comp_le _ _
    have hK : SubgroupFunctor.range ((B).map c₁) ≤ SubgroupFunctor.range ((B).map i) := by
      change SubgroupFunctor.range ((X).map ((B).map c₁)) ≤
        SubgroupFunctor.range ((X).map ((B).map i)) at hle
      rw [SubgroupFunctor.range_baseChangeHom b ((B).map c₁),
        SubgroupFunctor.range_baseChangeHom b ((B).map i)] at hle
      exact (SubgroupFunctor.baseChange_le_range_iff b ((B).map i)).mp hle
    have hF : SubgroupFunctor.range c₁ ≤ SubgroupFunctor.range i := by
      rw [SubgroupFunctor.range_baseChangeHom (algebraBaseMap F K) c₁,
        SubgroupFunctor.range_baseChangeHom (algebraBaseMap F K) i] at hK
      exact (SubgroupFunctor.baseChange_le_range_iff (algebraBaseMap F K) i).mp hK
    have hirep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
    exact ⟨hirep.liftOfLE c₁ hF, hirep.liftOfLE_comp c₁ hF⟩
  -- The Dynkin diagram of `D`: the two long-arm chains `0 — 2` and `4 — 5` of `E₆`.
  have hTitsD : ∃ (dH : TitsIndexData D) (J : Type u), dH.IsTypeA2Power J := by
    obtain ⟨dH⟩ := titsIndexExistence F D hDss
    obtain ⟨dHK⟩ := titsIndexExistence K ((B).obj D) hD_Ksc.isSemisimple
    obtain ⟨v₁, hv₁⟩ := dH.exists_cartan_equiv_of_fieldExtension dHK
    obtain ⟨v₂, hv₂⟩ := dHK.exists_cartan_equiv_of_splitPinning R.pinning
    have hzero (a : p.base.support) :
        p.rootDatum.root' a.val (d.absoluteCocharacter ν) = 0 ↔ e a ∉ shortArmAndCenter := by
      change d.pinning.rootDatum.root' a.val (d.absoluteCocharacter ν) = 0 ↔ _
      rw [hν' a]
      split_ifs with h
      · exact iff_of_false hm.ne' (fun h' => h' h)
      · exact iff_of_true rfl h
    let w : {a : p.base.support // p.rootDatum.root' a.val (d.absoluteCocharacter ν) = 0} ≃
        Fin 2 × Fin 2 :=
      (Equiv.subtypeEquiv
        (p := fun a : p.base.support => p.rootDatum.root' a.val (d.absoluteCocharacter ν) = 0)
        (q := fun i : Fin 6 => i ∉ shortArmAndCenter) e hzero).trans longArmEquiv.symm
    let s := fun a => w (R.vertices (v₂ (v₁ a)))
    have hw (z) : (longArmEquiv (w z)).val = e z.val := by
      simp only [w, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subtypeEquiv_apply]
      rfl
    have key (a c : dH.Vertex) :
        dH.cartan a c = if (s a).1 = (s c).1 then CartanMatrix.A 2 (s a).2 (s c).2 else 0 := by
      rw [← hv₁, ← hv₂, R.cartan_eq, ← longArm_cartan, hw, hw]
      exact hE _ _
    let v := v₁.trans (v₂.trans (R.vertices.trans
      (w.trans (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl (Fin 2))))))
    refine ⟨dH, ULift.{u} (Fin 2), v, fun a c => ⟨fun hac => ?_, fun hac => ?_⟩⟩
    · rw [key a c]
      split_ifs with h
      · rfl
      · exact absurd (congrArg ULift.down hac) h
    · rw [key a c]
      split_ifs with h
      · exact absurd (congrArg ULift.up h) hac
      · rfl
  -- The Dynkin diagram of `A`: a single `A₂`.
  have hTitsA : ∃ (dA : TitsIndexData A) (J : Type u), dA.IsTypeA2Power J := by
    obtain ⟨dA⟩ := titsIndexExistence F A hA.isSemisimple
    obtain ⟨dAK⟩ := titsIndexExistence K ((B).obj A) hA_K.isSemisimple
    obtain ⟨v₁, hv₁⟩ := dA.exists_cartan_equiv_of_fieldExtension dAK
    obtain ⟨v₂, hv₂⟩ := dAK.exists_cartan_equiv_of_splitPinning Q.pinning
    let v := v₁.trans (v₂.trans (Q.numbering.trans (Equiv.punitProd (Fin 2)).symm))
    refine ⟨dA, PUnit.{u + 1}, v, fun a c =>
      ⟨fun _ => ?_, fun hac => absurd (Subsingleton.elim _ _) hac⟩⟩
    rw [← hv₁, ← hv₂, Q.cartan_eq]
    rfl
  exact ⟨D, A, d₀ ≫ c₁, l ≫ c, hDcl, hcl, hDsc, hA, hcomm, hcont, hTitsD, hTitsA⟩

end Main

/-- The standard Levi complement statement for type `E₆`. -/
theorem typeE6StandardLeviComplement : TypeE6StandardLeviComplementStatement.{u} := by
  intro F K _ _ _ _ _ _ G _ _ hG d e hE C₁ c₁ hc₁ hC₁ ν ν₁ ν₃ m m₁ m₃ hm hm₁ hm₃ hν hν₁ hν₃ hrep
  exact d.exists_standardLeviComplement_typeE6 e hG hE c₁ hc₁ hC₁ ν m hm hν hrep

end Langlands.GroupScheme
