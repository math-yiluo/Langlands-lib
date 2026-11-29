import Langlands.GroupScheme.Absolute.SplitBruhatDecompositionStatement
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Rational.BruhatFlagCellProof
import Langlands.GroupScheme.Rational.RelativeWeylGroupRestrictProof
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Reductive.SplitLeviGluingLocalBaseChange
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.WeylPointTransport
import Langlands.GroupScheme.Dynamic.OppositeBaseChange
import Langlands.GroupScheme.Dynamic.QuotientFiberBaseChange
import Langlands.GroupScheme.ParabolicQuotientProperReduction
import Langlands.AlgebraicGeometry.RelativeFibreClosedImmersion

/-! # Split Bruhat partitions of the group and flag quotient -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace BruhatCell

private theorem immersionPartition_of_fieldPoints {S : Scheme.{u}} {I : Type u} {Y : Over S}
    {X : I → Over S} (f : ∀ w, X w ⟶ Y)
    (himm : ∀ w, IsImmersion (f w).left)
    (hfield : ∀ (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ S) (x : Over.mk a ⟶ Y),
      ∃! w, ∃ c : Over.mk a ⟶ X w, c ≫ f w = x) :
    IsImmersionPartition f := by
  refine ⟨himm, hfield, ?_⟩
  intro x
  let a := Y.left.fromSpecResidueField x ≫ Y.hom
  let z : Over.mk a ⟶ Y := Over.homMk (Y.left.fromSpecResidueField x) rfl
  have hrange (w : I) : x ∈ Set.range (f w).left ↔
      ∃ c : Over.mk a ⟶ X w, c ≫ f w = z := by
    constructor
    · rintro ⟨y, rfl⟩
      let := himm w
      let l := Spec.map (inv ((f w).left.residueFieldMap y)) ≫ (X w).left.fromSpecResidueField y
      have hl : l ≫ (f w).left = Y.left.fromSpecResidueField ((f w).left y) := by
        dsimp only [l]
        rw [Category.assoc, ← (f w).left.SpecMap_residueFieldMap_fromSpecResidueField,
          ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
      refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
      rw [← Over.w (f w), ← Category.assoc, hl]
      rfl
    · rintro ⟨c, hc⟩
      let s : Spec (Y.left.residueField x) := IsLocalRing.closedPoint _
      refine ⟨c.left s, ?_⟩
      have h := congrArg (fun φ : Over.mk a ⟶ Y => φ.left s) hc
      change ((c.left ≫ (f w).left) s : Y.left) = Y.left.fromSpecResidueField x s at h
      rwa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h
  simpa only [hrange] using hfield (Y.left.residueField x) a z

private theorem mem_doubleCoset_baseChange_iff {S S' : Scheme.{u}} (a : S' ⟶ S)
    {G : GroupScheme S} (F H : SubgroupFunctor G) (n : Over.mk (𝟙 S) ⟶ G.X)
    {X : Over S'} (g : X ⟶ ((GroupScheme.baseChange a).obj G).X) :
    g ∈ DoubleCoset.doubleCoset
        (((GroupScheme.baseChange a).obj G).constantPoint (baseChangeBasePoint a G n) X)
        ((F.baseChange a).carrier X : Set _) ((H.baseChange a).carrier X : Set _) ↔
      baseChangePointsEquiv a G X g ∈ DoubleCoset.doubleCoset
        (G.constantPoint n ((Over.map a).obj X))
        (F.carrier ((Over.map a).obj X) : Set _) (H.carrier ((Over.map a).obj X) : Set _) := by
  let e := baseChangePointsEquiv a G X
  rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨l, hl, r, hr, rfl⟩
    refine ⟨e l, hl, e r, hr, ?_⟩
    rw [map_mul, map_mul, baseChangePointsEquiv_constantPoint]
  · rintro ⟨l, hl, r, hr, hg⟩
    refine ⟨e.symm l, ?_, e.symm r, ?_, e.injective ?_⟩
    · change e (e.symm l) ∈ F.carrier ((Over.map a).obj X)
      rwa [MulEquiv.apply_symm_apply]
    · change e (e.symm r) ∈ H.carrier ((Over.map a).obj X)
      rwa [MulEquiv.apply_symm_apply]
    · change e g = baseChangePointsEquiv a G X _
      simpa only [e, map_mul, MulEquiv.apply_symm_apply, baseChangePointsEquiv_constantPoint] using hg

section Multiplication

variable {k : Type u} [Field k]
  {G U V B : GroupScheme (Spec (CommRingCat.of k))}
  (u : U ⟶ G) (v : V ⟶ G) (b : B ⟶ G)
  (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)

private theorem exists_parametrization_lift_iff {X : Over (Spec (CommRingCat.of k))}
    (g : X ⟶ G.X) :
    (∃ c : X ⟶ (factor u v n).X ⊗ B.X, c ≫ parametrization u v b n = g) ↔
      g ∈ DoubleCoset.doubleCoset (G.constantPoint n X)
        (((SubgroupFunctor.range (v ≫ (G.innerIso n).hom) ⊓ SubgroupFunctor.range u).carrier X) :
          Set (X ⟶ G.X)) ((SubgroupFunctor.range b).carrier X : Set (X ⟶ G.X)) := by
  let j := subgroupIntersectionHom (v ≫ (G.innerIso n).hom) u
  rw [DoubleCoset.mem_doubleCoset, ← range_subgroupIntersectionHom]
  constructor
  · rintro ⟨c, hc⟩
    let a := c ≫ fst (factor u v n).X B.X
    let d := c ≫ snd (factor u v n).X B.X
    refine ⟨a ≫ j.hom.hom, ⟨a, rfl⟩, d ≫ b.hom.hom, ⟨d, rfl⟩, ?_⟩
    rw [← hc, ← lift_comp_fst_snd c, lift_parametrization]
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨lift a d, lift_parametrization u v b n a d⟩

private theorem exists_parametrization_lift_mul {X : Over (Spec (CommRingCat.of k))}
    {g d : X ⟶ G.X} (hd : d ∈ (SubgroupFunctor.range b).carrier X)
    (hg : ∃ c : X ⟶ (factor u v n).X ⊗ B.X, c ≫ parametrization u v b n = g) :
    ∃ c : X ⟶ (factor u v n).X ⊗ B.X, c ≫ parametrization u v b n = g * d := by
  obtain ⟨l, hl, r, hr, he⟩ :=
    DoubleCoset.mem_doubleCoset.mp ((exists_parametrization_lift_iff u v b n g).mp hg)
  apply (exists_parametrization_lift_iff u v b n (g * d)).mpr
  refine DoubleCoset.mem_doubleCoset.mpr ⟨l, hl, r * d, mul_mem hr hd, ?_⟩
  rw [he, mul_assoc]

private theorem exists_parametrization_lift_baseChange_iff {K : Type u} [Field K]
    (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {X : Over (Spec (CommRingCat.of K))} (g : X ⟶ ((GroupScheme.baseChange a).obj G).X) :
    let Bc := GroupScheme.baseChange a
    let u' := Bc.map u
    let v' := Bc.map v
    let b' := Bc.map b
    let n' := baseChangeBasePoint a G n
    (∃ c : X ⟶ (factor u' v' n').X ⊗ (Bc.obj B).X, c ≫ parametrization u' v' b' n' = g) ↔
      ∃ c : (Over.map a).obj X ⟶ (factor u v n).X ⊗ B.X,
        c ≫ parametrization u v b n = baseChangePointsEquiv a G X g := by
  dsimp only
  rw [exists_parametrization_lift_iff, exists_parametrization_lift_iff,
    ← baseChange_innerIso_hom, ← Functor.map_comp,
    SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.inf_baseChange]
  exact mem_doubleCoset_baseChange_iff a _ _ n g

end Multiplication

section WeylRepresentatives

variable {k K : Type u} [Field k] [Field K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (i : T.toGrp ⟶ G)

local notation "E" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private def baseChangeNormalizerPoint [Mono ((GroupScheme.baseChange a).map i).hom.hom.left]
    (n : normalizerPoints i) :
    normalizerPoints (T := (CommGroupScheme.baseChange a).obj T) ((GroupScheme.baseChange a).map i) := by
  refine ⟨baseChangeBasePoint a G n.val, ?_⟩
  rw [← torusNormalizer_carrier_base (T := (CommGroupScheme.baseChange a).obj T)
    ((GroupScheme.baseChange a).map i), mem_torusNormalizer_baseChange_iff a i]
  rw [← constantPoint_self ((GroupScheme.baseChange a).obj G) (baseChangeBasePoint a G n.val),
    baseChangePointsEquiv_constantPoint]
  exact (normalizerPointsRestrict i ((Over.map a).obj E) n).property

private theorem bijective_weylClasses_baseChange [Mono ((GroupScheme.baseChange a).map i).hom.hom.left]
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (n : relativeWeylGroup i → normalizerPoints i)
    (hn : ∀ w, (QuotientGroup.mk (n w) : relativeWeylGroup i) = w) :
    Function.Bijective
      (fun w => (QuotientGroup.mk (baseChangeNormalizerPoint a i (n w)) :
        relativeWeylGroup (T := (CommGroupScheme.baseChange a).obj T)
          ((GroupScheme.baseChange a).map i))) := by
  let e := (relativeWeylGroupPointEquiv (T := (CommGroupScheme.baseChange a).obj T)
    ((GroupScheme.baseChange a).map i)).trans
    (pointWeylGroupBaseChangeEquiv a i E)
  have hcomp (w : relativeWeylGroup i) :
      e (QuotientGroup.mk (baseChangeNormalizerPoint a i (n w))) =
        relativeWeylGroupRestrict i ((Over.map a).obj E) w := by
    conv_rhs => rw [← hn w, relativeWeylGroupRestrict_mk]
    dsimp only [e, MulEquiv.trans_apply, relativeWeylGroupPointEquiv, pointWeylGroupBaseChangeEquiv]
    rw [QuotientGroup.congr_mk, QuotientGroup.congr_mk]
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    change baseChangePointsEquiv a G E (baseChangeBasePoint a G (n w).val) =
      G.constantPoint (n w).val ((Over.map a).obj E)
    rw [← constantPoint_self ((GroupScheme.baseChange a).obj G) (baseChangeBasePoint a G (n w).val),
      baseChangePointsEquiv_constantPoint]
  let : ConnectedSpace ((Over.map a).obj E).left :=
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of K)))
  have h := relativeWeylGroupRestrict_bijective k G hG T i hi ((Over.map a).obj E)
  convert e.symm.bijective.comp h using 1
  funext w
  exact (e.symm_apply_eq.mpr (hcomp w).symm).symm

end WeylRepresentatives

section GroupPartition

variable {k : Type u} [Field k]
  {G U V B : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local notation "χ" => CommGroupScheme.groupHom ν ≫ i
local notation "χminus" => CommGroupScheme.groupHom
  (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫ χ

private theorem existsUnique_groupCell_on_fieldExtension
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (hν : IsGenericCocharacter i ν) (u : U ⟶ G) (v : V ⟶ G) (b : B ⟶ G)
    (hu : (Dynamic.unipotent χ).IsRepresentedBy u) (huc : IsClosedSubgroup u)
    (hv : (Dynamic.unipotent χminus).IsRepresentedBy v) (hb : (Dynamic.parabolic χ).IsRepresentedBy b)
    (n : relativeWeylGroup i → normalizerPoints i)
    (hn : ∀ w, (QuotientGroup.mk (n w) : relativeWeylGroup i) = w)
    (K : Type u) [Field K] [Algebra k K] :
    let X := (Over.map (algebraBaseMap k K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K))))
    ∀ g : X ⟶ G.X, ∃! w, ∃ c : X ⟶ (factor u v (n w).val).X ⊗ B.X,
      c ≫ parametrization u v b (n w).val = g := by
  dsimp only
  intro g
  let a := algebraBaseMap k K
  let E := Over.mk (𝟙 (Spec (CommRingCat.of K)))
  let Bc := GroupScheme.baseChange a
  let G' := Bc.obj G
  let T' := (CommGroupScheme.baseChange a).obj T
  let i' : T'.toGrp ⟶ G' := Bc.map i
  let ν' := cocharacterLattice.baseChange a T ν
  let χ' := CommGroupScheme.groupHom ν' ≫ i'
  let u' := Bc.map u
  let v' := Bc.map v
  let b' := Bc.map b
  let : Smooth G.X.hom := hG.smooth
  have hG' : IsConnectedReductive G' := connectedReductiveFieldExtensionStatement k K G hG
  let : IsAffineHom G'.X.hom := hG'.isAffineHom
  have hi' : IsMaximalTorus i' := (maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi
  have hs' : IsMaximalSplitTorus i' := hi'.isMaximalSplitTorus (hT.baseChange a)
  let : IsClosedImmersion i'.hom.hom.left := hi'.2.1
  have hν' : IsGenericCocharacter i' ν' :=
    LeviGluing.IsGenericCocharacter.baseChange K hT i hν
  have hχ : Dynamic.baseChangeCocharacter a χ = χ' :=
    LeviGluing.baseChange_groupHom_comp K ν i
  have hu' : (Dynamic.unipotent χ').IsRepresentedBy u' := by
    rw [← hχ, Dynamic.unipotent_baseChange]
    exact hu.baseChange a
  have hv' : (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of K)) (-1)) ≫ χ')).IsRepresentedBy v' := by
    rw [← hχ, ← Dynamic.baseChangeCocharacter_powerHom, Dynamic.unipotent_baseChange]
    exact hv.baseChange a
  have hb' : (Dynamic.parabolic χ').IsRepresentedBy b' := by
    rw [← hχ, Dynamic.parabolic_baseChange]
    exact hb.baseChange a
  let n' (w : relativeWeylGroup i) : normalizerPoints i' := baseChangeNormalizerPoint a i (n w)
  let g' := (baseChangePointsEquiv a G E).symm g
  have hg' : baseChangePointsEquiv a G E g' = g := MulEquiv.apply_symm_apply _ _
  let P' := (Dynamic.parabolic χ').carrier E
  have hcell (w : relativeWeylGroup i) :
      (∃ c : (Over.map a).obj E ⟶ (factor u v (n w).val).X ⊗ B.X,
        c ≫ parametrization u v b (n w).val = g) ↔
      relativeWeylToDoubleCosets i' ν' (QuotientGroup.mk (n' w)) = DoubleCoset.mk P' P' g' := by
    have hc := (rationalBruhatCell K G' hG' T' i' hs' ν' hν' _ _ _ b' u' v' hb' hu'
      (huc.baseChange a) hv' (n' w)).2 g'
    have htransport := exists_parametrization_lift_baseChange_iff u v b (n w).val a g'
    dsimp only at htransport
    rw [← hg', ← htransport]
    change (∃ c : E ⟶ (factor u' v' (n' w).val).X ⊗ (Bc.obj B).X,
      c ≫ parametrization u' v' b' (n' w).val = g') ↔ _
    rw [hc, relativeWeylToDoubleCosets_mk, DoubleCoset.eq]
    dsimp only [P']
    rw [← hb'.2]
    constructor
    · rintro ⟨p, q, he⟩
      exact ⟨_, SubgroupFunctor.mem_range.mpr ⟨p, rfl⟩, _,
        SubgroupFunctor.mem_range.mpr ⟨q, rfl⟩, he⟩
    · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, he⟩
      exact ⟨p, q, he⟩
  have hweyl := bijective_weylClasses_baseChange a i hG (hi.isMaximalSplitTorus hT) n hn
  have hcoset := (hasRationalBruhatDecomposition_iff_bijective i' ν').mp
    (rationalBruhat K G' hG' T' i' hs' ν' hν')
  obtain ⟨w, hw, huniq⟩ := (hcoset.comp hweyl).existsUnique (DoubleCoset.mk P' P' g')
  exact ⟨w, (hcell w).mpr hw, fun w' hw' => huniq w' ((hcell w').mp hw')⟩

end GroupPartition

end BruhatCell

namespace BruhatFlagCell

variable {k : Type u} [Field k]
  {G U V B : GroupScheme (Spec (CommRingCat.of k))} {Q : Over (Spec (CommRingCat.of k))}
  (b : B ⟶ G) (q : G.X ⟶ Q)

private theorem exists_quotient_lift_on_fieldTest (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (v : V ⟶ G)
    (hb : (Dynamic.parabolic χ).IsRepresentedBy b) (hbc : IsClosedSubgroup b)
    (hv : (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫ χ)).IsRepresentedBy v)
    [Smooth q.left] [Surjective q.left] [QuasiCompact q.left]
    (hfib : ∀ (X : Over (Spec (CommRingCat.of k))) (g h : X ⟶ G.X),
      g ≫ q = h ≫ q ↔ g⁻¹ * h ∈ (SubgroupFunctor.range b).carrier X)
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (x : Over.mk a ⟶ Q) : ∃ g : Over.mk a ⟶ G.X, g ≫ q = x := by
  let : Algebra k K := (Spec.preimage a).hom.toAlgebra
  let d := algebraBaseMap k K
  let E := Over.mk (𝟙 (Spec (CommRingCat.of K)))
  have ha : (Over.map d).obj E = Over.mk a := by
    change Over.mk (𝟙 _ ≫ d) = Over.mk a
    rw [Category.id_comp, show d = a from Spec.map_preimage a]
  revert x
  rw [← ha]
  intro x
  let Bc := GroupScheme.baseChange d
  let b' := Bc.map b
  let v' := Bc.map v
  let χ' := Dynamic.baseChangeCocharacter d χ
  let q' := (Over.pullback d).map q
  have hG' : IsConnectedReductive (Bc.obj G) := connectedReductiveFieldExtensionStatement k K G hG
  have hb' : (Dynamic.parabolic χ').IsRepresentedBy b' := by
    rw [Dynamic.parabolic_baseChange]
    exact hb.baseChange d
  have hv' : (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of K)) (-1)) ≫ χ')).IsRepresentedBy v' := by
    rw [← Dynamic.baseChangeCocharacter_powerHom, Dynamic.unipotent_baseChange]
    exact hv.baseChange d
  have hfib' : ∀ (X : Over (Spec (CommRingCat.of K))) (g h : X ⟶ (Bc.obj G).X),
      g ≫ q' = h ≫ q' ↔ g⁻¹ * h ∈ (SubgroupFunctor.range b').carrier X := by
    rw [hb'.2]
    apply dynamicParabolicQuotient_fiber_baseChange d χ q
    simpa only [hb.2] using hfib
  let : Smooth q'.left := MorphismProperty.overPullbackMap (P := @Smooth) d q inferInstance
  let : Surjective q'.left := MorphismProperty.overPullbackMap (P := @Surjective) d q inferInstance
  let : QuasiCompact q'.left := MorphismProperty.overPullbackMap (P := @QuasiCompact) d q inferInstance
  let e := (Over.mapPullbackAdj d).homEquiv E Q
  obtain ⟨g', hg'⟩ :=
    exists_rational_lift_of_dynamicParabolic hG' χ' hb' (hbc.baseChange d) hv' q' hfib' (e x)
  refine ⟨baseChangePointsEquiv d G E g', ?_⟩
  rw [← ParabolicQuotient.baseChangePointsEquiv_comp_map d G q E g']
  change e.symm (g' ≫ q') = x
  rw [hg', Equiv.symm_apply_apply]

private theorem existsUnique_flagCell_of_groupCell (u : U ⟶ G) (v : V ⟶ G)
    {I : Type u} (n : I → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X))
    (hfib : ∀ (X : Over (Spec (CommRingCat.of k))) (g h : X ⟶ G.X),
      g ≫ q = h ≫ q ↔ g⁻¹ * h ∈ (SubgroupFunctor.range b).carrier X)
    {X : Over (Spec (CommRingCat.of k))} (x : X ⟶ Q) {g : X ⟶ G.X} (hg : g ≫ q = x)
    (hcell : ∃! w, ∃ c : X ⟶ (BruhatCell.factor u v (n w)).X ⊗ B.X,
      c ≫ BruhatCell.parametrization u v b (n w) = g) :
    ∃! w, ∃ c : X ⟶ (BruhatCell.factor u v (n w)).X, c ≫ parametrization u v q (n w) = x := by
  obtain ⟨w, ⟨c, hc⟩, huniq⟩ := hcell
  refine ⟨w, ⟨c ≫ fst _ _, ?_⟩, ?_⟩
  · rw [← lift_groupParametrization_comp b u v q hfib (n w) (c ≫ fst _ _) (c ≫ snd _ _),
      lift_comp_fst_snd, ← Category.assoc, hc, hg]
  · rintro w' ⟨c', hc'⟩
    let l := lift c' (1 : X ⟶ B.X)
    let g' := l ≫ BruhatCell.parametrization u v b (n w')
    have hg' : g' ≫ q = x := by
      rw [show g' ≫ q = l ≫ BruhatCell.parametrization u v b (n w') ≫ q by
        simp only [g', Category.assoc]]
      exact (lift_groupParametrization_comp b u v q hfib (n w') c' 1).trans hc'
    have hd := (hfib X g' g).mp (hg'.trans hg.symm)
    have h := BruhatCell.exists_parametrization_lift_mul u v b (n w') hd ⟨l, rfl⟩
    rw [mul_inv_cancel_left] at h
    exact huniq w' h

end BruhatFlagCell

/-- A split Borel pair gives the Bruhat partition on the group and on each
quotient with the Borel right-coset fibre relation. -/
theorem splitBruhatDecomposition : SplitBruhatDecompositionStatement.{u} := by
  intro k _ G B T b i hG hPair hT
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hB, hi, f, hf⟩ := hPair
  obtain ⟨ν, hν, hb⟩ := (regularCocharacterBorel k G hG T i hT hi).2.2 B b f hB hf
  let χ := CommGroupScheme.groupHom ν ≫ i
  let χminus := CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of k)) (-1)) ≫ χ
  let u := Dynamic.Affine.unipotentHom χ
  let v := Dynamic.Affine.unipotentHom χminus
  have hu := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have huc := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have hv := Dynamic.Affine.isRepresentedBy_unipotentHom χminus
  have hνgen : IsGenericCocharacter i ν := hν
  have hs := hi.isMaximalSplitTorus hT
  let n : relativeWeylGroup i → normalizerPoints i :=
    fun w => Classical.choose (QuotientGroup.mk_surjective w)
  have hn (w : relativeWeylGroup i) : QuotientGroup.mk (n w) = w :=
    Classical.choose_spec (QuotientGroup.mk_surjective w)
  have hfield (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (g : Over.mk a ⟶ G.X) : ∃! w, ∃ c : Over.mk a ⟶ (BruhatCell.factor u v (n w).val).X ⊗ B.X,
        c ≫ BruhatCell.parametrization u v b (n w).val = g := by
    let : Algebra k K := (Spec.preimage a).hom.toAlgebra
    have ha : (Over.map (algebraBaseMap k K)).obj (Over.mk (𝟙 _)) = Over.mk a := by
      change Over.mk (𝟙 _ ≫ algebraBaseMap k K) = Over.mk a
      rw [Category.id_comp, show algebraBaseMap k K = a from Spec.map_preimage a]
    revert g
    rw [← ha]
    exact BruhatCell.existsUnique_groupCell_on_fieldExtension i ν hG hi hT hνgen
      u v b hu huc hv hb n hn K
  refine ⟨ν, hν, hb, n, hn, BruhatCell.immersionPartition_of_fieldPoints _ ?_ hfield, ?_⟩
  · intro w
    exact (rationalBruhatCell k G hG T i hs ν hνgen _ _ _ b u v hb hu huc hv (n w)).1
  · intro Q q _ _ _ hfib
    have hparFib : ∀ (X : Over (Spec (CommRingCat.of k))) (g h : X ⟶ G.X),
        g ≫ q = h ≫ q ↔ g⁻¹ * h ∈ (Dynamic.parabolic χ).carrier X := by
      simpa only [hb.2] using hfib
    refine BruhatCell.immersionPartition_of_fieldPoints _ (fun w => ?_) ?_
    · exact ((rationalBruhatFlagCell k G hG T i hs ν hνgen Q q hparFib).1 (n w)).1
    · intro K _ a x
      obtain ⟨g, hg⟩ :=
        BruhatFlagCell.exists_quotient_lift_on_fieldTest b q hG χ v hb hB.isClosedSubgroup hv hfib K a x
      exact BruhatFlagCell.existsUnique_flagCell_of_groupCell b q u v
        (fun w => (n w).val) hfib x hg (hfield K a g)

end Langlands.GroupScheme
