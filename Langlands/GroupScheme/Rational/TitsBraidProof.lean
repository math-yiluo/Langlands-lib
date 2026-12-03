import Langlands.GroupScheme.Rational.TitsBraidStatement
import Langlands.GroupScheme.Rational.SteinbergCanonicalGaloisTransport
import Langlands.GroupScheme.Reductive.AffinePinnedFppfAutomorphismExtraction
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.Reductive.LocalSplitRankOneNormal
import Langlands.GroupScheme.Reductive.LocalSplitRootPairUniqueness
import Langlands.GroupScheme.Reductive.LocalSplitRootDatumExistence
import Langlands.GroupScheme.Reductive.LocalSplitWeylChains
import Langlands.GroupScheme.Reductive.LocalRankOneWeylNormalization
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport

/-! # Braid relations for the pinned Tits lifts -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open LocalSplitCell CoordinateRootDatum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The additions to the two simple-root coefficients after repeated reflection pairs. -/
private def reflectionPairCoefficients (A B X Y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (r, s) := reflectionPairCoefficients A B X Y n
    let t := -s - Y - A * r
    (-r - X - B * t, t)

private theorem reflection_pair_pow_apply {I J : Type u}
    (P : RootDatum J (I → ℤ) (I → ℤ)) (c j : J) (x : I → ℤ) (n : ℕ) :
    ((P.reflection c * P.reflection j) ^ n) x =
      let rs := reflectionPairCoefficients (P.pairing c j) (P.pairing j c)
        (P.coroot' c x) (P.coroot' j x) n
      x + rs.1 • P.root c + rs.2 • P.root j := by
  induction n with
  | zero => simp [reflectionPairCoefficients]
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih]
    dsimp only [reflectionPairCoefficients]
    simp only [LinearEquiv.mul_apply, RootPairing.reflection_apply, map_add, map_sub, map_smul,
      RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same]
    module

set_option maxHeartbeats 800000 in
private theorem orderOf_simple_reflection_mul {I J : Type u}
    {P : RootDatum J (I → ℤ) (I → ℤ)} [Finite J] [P.IsReduced] {b : P.Base} {c j : J}
    (hc : c ∈ b.support) (hj : j ∈ b.support) (hcj : c ≠ j) :
    orderOf (P.reflection c * P.reflection j) =
      braidLength (P.pairingIn ℤ c j * P.pairingIn ℤ j c) := by
  have cases := simple_pair_cases hc hj hcj
  simp only [pairingIn_eq_pairing] at cases ⊢
  rcases cases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> norm_num [braidLength] <;>
    apply (orderOf_eq_iff (by decide)).2 <;> constructor
  all_goals first
    | intro n hn hpos heq
      have h := congrArg (fun f : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) => P.coroot' c (f (P.root c))) heq
      change P.coroot' c (((P.reflection c * P.reflection j) ^ n) (P.root c)) =
        P.coroot' c (P.root c) at h
      rw [reflection_pair_pow_apply] at h
      interval_cases n <;>
        simp only [reflectionPairCoefficients, map_add, map_smul,
          RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same, h₁, h₂] at h <;>
        norm_num at h
    | apply LinearEquiv.ext
      intro x
      simp only [reflection_pair_pow_apply, reflectionPairCoefficients, h₁, h₂,
        LinearEquiv.coe_one, id_eq]
      module

private theorem titsBraidExponent_eq_orderOf_reflections {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (a b : p.base.support) :
    p.titsBraidExponent a b = orderOf (p.rootDatum.reflection a * p.rootDatum.reflection b) := by
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  unfold SplitPinning.titsBraidExponent
  rw [← orderOf_injective (relativeWeylCharacterAction p.inclusion)
    (p.isSplitTorus.relativeWeylCharacterAction_injective p.inclusion), map_mul]
  simp only [SplitPinning.titsWeylProjection_titsNormalizerGenerator,
    relativeWeylCharacterAction_mk, SplitPinning.weylAction_titsNormalizerPoint]

private theorem orderOf_reflection_mul_equiv {I J J' M N : Type u}
    [AddCommGroup M] [AddCommGroup N]
    {A : RootDatum J M N} {P : RootDatum J' (I → ℤ) (I → ℤ)}
    (e : RootPairing.Equiv A P) (a b : J) :
    orderOf (A.reflection a * A.reflection b) =
      orderOf (P.reflection (e.indexEquiv a) * P.reflection (e.indexEquiv b)) := by
  let φ : (M ≃ₗ[ℤ] M) →* ((I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :=
    { toFun := fun g => e.weightEquiv.symm.trans (g.trans e.weightEquiv)
      map_one' := by
        apply LinearEquiv.ext
        exact e.weightEquiv.apply_symm_apply
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro x
        change e.weightEquiv (g (h (e.weightEquiv.symm x))) =
          e.weightEquiv (g (e.weightEquiv.symm (e.weightEquiv (h (e.weightEquiv.symm x)))))
        rw [LinearEquiv.symm_apply_apply] }
  have hφ : Function.Injective φ := by
    intro g h eq
    apply LinearEquiv.ext
    intro x
    apply e.weightEquiv.injective
    have he := LinearEquiv.congr_fun eq (e.weightEquiv x)
    change e.weightEquiv (g (e.weightEquiv.symm (e.weightEquiv x))) =
      e.weightEquiv (h (e.weightEquiv.symm (e.weightEquiv x))) at he
    simpa only [LinearEquiv.symm_apply_apply] using he
  have hr (c : J) : φ (A.reflection c) = P.reflection (e.indexEquiv c) := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.weightEquiv.surjective x
    change e.weightEquiv (A.reflection c (e.weightEquiv.symm (e.weightEquiv y))) =
      P.reflection (e.indexEquiv c) (e.weightEquiv y)
    rw [LinearEquiv.symm_apply_apply, e.weightEquiv_reflection]
  rw [← orderOf_injective φ hφ, map_mul, hr, hr]

private theorem IsFibrewiseRootDatumOf.actual_field {k : Type u} [Field k]
    {I : Type u} [Fintype I] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : splitTorus (Spec (CommRingCat.of k)) I ⟶ G} {J : Type u}
    {P : RootDatum J (I → ℤ) (I → ℤ)} (hP : IsFibrewiseRootDatumOf I G i P) :
    IsRootDatumOf i (fieldRealization k P) := by
  let S := Spec (CommRingCat.of k)
  have hb : algebraBaseMap k k = 𝟙 S := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  suffices ∀ f : S ⟶ S, f = 𝟙 S →
      (letI : IsAffineHom ((GroupScheme.baseChange f).obj G).X.hom :=
        inferInstanceAs (IsAffineHom (pullback.snd G.X.hom f))
       IsRootDatumOf ((splitTorus.baseChangeIso f I).inv ≫ (GroupScheme.baseChange f).map i)
         (fieldRealization k P)) → IsRootDatumOf i (fieldRealization k P) from
    this _ hb (hP.field k)
  rintro f rfl hf
  let : IsAffineHom ((GroupScheme.baseChange (𝟙 S)).obj G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (𝟙 S)))
  have hn := ((Functor.mapGrpNatIso Over.pullbackId) ≪≫ Functor.mapGrpIdIso).hom.naturality i
  change (GroupScheme.baseChange (𝟙 S)).map i ≫ (GroupScheme.baseChangeIdIso G).hom =
    (GroupScheme.baseChangeIdIso (splitTorus S I)).hom ≫ i at hn
  have h := IsRootDatumOf.comp_iso hf (GroupScheme.baseChangeIdIso G)
  simpa only [Category.assoc, hn, splitTorus.baseChangeIso_id, Iso.inv_hom_id_assoc] using h

section PinnedParametrizations

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {I : Type u} [Fintype I]
  {i : splitTorus (Spec (CommRingCat.of k)) I ⟶ G}
  (t : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I)
  (ht : p.inclusion ≫ (Iso.refl G).hom = CommGroupScheme.groupHom t.hom ≫ i)

include ht in
private theorem isRootParametrization_pinned (a : p.base.support) (m : I → ℤ)
    (hm : splitTorus.exponentCharacter _ I m = characterLattice.congr t (p.rootDatum.root a)) :
    IsRootParametrization i m (p.normalizedSimpleRootParametrizations a).hom := by
  let x := p.normalizedSimpleRootParametrizations a
  have hsub := RelativeRoot.subgroup_comap_of_transport t (Iso.refl G) ht (p.rootDatum.root a)
  simp only [← hm, Iso.refl_hom, SubgroupFunctor.comap_id] at hsub
  refine ⟨?_, x.isClosedSubgroup, ?_⟩
  · rw [hsub]
    exact x.represents
  · intro Z z s
    have hi := RelativeRoot.inverse_transport_square t (Iso.refl G) ht
    simp only [Iso.refl_inv, Category.comp_id] at hi
    have hχ : VectorGroup.charValue (p.rootDatum.root a) Z
        (z ≫ (CommGroupScheme.groupHom t.inv).hom.hom) =
        VectorGroup.charValue (S := splitTorus.commGroupScheme _ I)
          (splitTorus.exponentCharacter _ I m) Z z := by
      rw [hm, characterLattice.congr_apply]
      unfold VectorGroup.charValue
      rw [← comp_groupHom_comp z t.inv (p.rootDatum.root a)]
    have hx := x.torus_equivariant Z (z ≫ (CommGroupScheme.groupHom t.inv).hom.hom) s
    rw [hχ] at hx
    simpa only [rootPoint, hi, Grp.comp_hom_hom, Category.assoc] using hx

include ht in
private theorem weylPoint_eq_pinned [DecidableEq I] (a : p.base.support) (m : I → ℤ)
    (hm : splitTorus.exponentCharacter _ I m = characterLattice.congr t (p.rootDatum.root a))
    {xm : Ga k ⟶ G} (hxm : IsRootParametrization i (-m) xm) {f : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hn : IsWeylPoint i (weylPoint (p.normalizedSimpleRootParametrizations a).hom xm) f) :
    weylPoint (p.normalizedSimpleRootParametrizations a).hom xm =
      (p.titsNormalizerPoint a : rationalPoints G) := by
  let x := p.normalizedSimpleRootParametrizations a
  let z : rationalPoints G := rootPoint xm (Over.mk (𝟙 _)) (-1)
  have hz : z ∈ (RelativeRoot.subgroup (S := splitTorus.commGroupScheme _ I) i
      (-(characterLattice.congr t (p.rootDatum.root a)))).carrier (Over.mk (𝟙 _)) := by
    rw [← hm, ← splitTorus.exponentCharacter_neg]
    exact hxm.rootPoint_mem _ _
  have hpoint : weylPoint x.hom xm = z * x.unitPoint * z := by
    rw [x.unitPoint_eq]
    rfl
  have hnorm := hn.mem_normalizerPoints
  rw [hpoint] at hnorm
  have hq : RelativeRoot.IsOppositeFactorPair i (characterLattice.congr t (p.rootDatum.root a))
      x.unitPoint (z, z) := ⟨hz, hz, hnorm⟩
  have h := x.eq_oppositeFactorPair ((RelativeRoot.isOppositeFactorPair_changeTorus_iff t
    (by simpa only [Iso.refl_hom, Category.comp_id] using ht)).mp hq)
  rw [hpoint]
  change z * x.unitPoint * z = x.reflectionRepresentative.point
  rw [x.reflectionRepresentative_point, ← h]

end PinnedParametrizations

private theorem exists_normalSimpleData_of_pinned_maps
    {k : Type u} [Field k] {I J : Type u} [Fintype I] [DecidableEq I]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsReductive G) (i : splitTorus (Spec (CommRingCat.of k)) I ⟶ G)
    (hi : IsClosedSubgroup i) (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i)
    {P : RootDatum J (I → ℤ) (I → ℤ)} (hP : IsFibrewiseRootDatumOf I G i P) (b : P.Base)
    [Finite J] [P.IsReduced] (xp : b.support → (Ga k ⟶ G))
    (hp : ∀ a : b.support, IsRootParametrization i (P.root a) (xp a)) :
    ∃ u : J → (Ga k ⟶ G), (∀ a : b.support, u a = xp a) ∧
      IsNormalSimpleData i P b (descWord P b) u := by
  classical
  let negative (a : b.support) : J := P.reflectionPerm a a
  have hroot (a : b.support) : P.root (negative a) = -P.root a := by
    simp only [negative, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hns (a : b.support) : negative a ∉ b.support := by
    intro ha
    apply b.root_ne_neg_of_ne ha a.property (fun e => P.ne_neg (i := (a : J)) e.symm)
    exact hroot a
  have hinj : Function.Injective negative := by
    intro a a' h
    apply Subtype.ext
    apply P.root.injective
    have he := congrArg P.root h
    simpa only [hroot, neg_inj] using he
  choose v hv using fun α : J => LocalRootGroup.exists_rootParametrization_of_flat i hG hmax hP α
  have hex (a : b.support) : ∃ w : Ga k ⟶ G,
      IsRootParametrization i (P.root (negative a)) w ∧
        IsWeylPoint i (weylPoint (xp a) w) (P.reflection a) := by
    obtain ⟨d, hd⟩ := exists_unit_weylNormalization hG i hi hmax hP (a : J) (hp a)
      (by rw [← hroot a]; exact hv (negative a))
    exact ⟨_, (hv (negative a)).scale d, hd⟩
  choose vneg hvneg using hex
  let u (α : J) : Ga k ⟶ G :=
    if ha : α ∈ b.support then xp ⟨α, ha⟩
    else if ha : ∃ a : b.support, negative a = α then vneg ha.choose
    else v α
  have hpos (a : b.support) : u a = xp a := dite_eq_left a.property
  have hneg (a : b.support) : u (negative a) = vneg a := by
    have he : ∃ a' : b.support, negative a' = negative a := ⟨a, rfl⟩
    simp only [u, dite_eq_right (hns a), dite_eq_left he, hinj he.choose_spec]
  have hparam (a : J) (ha : a ∈ b.support) : IsRootParametrization i (P.root a) (u a) ∧
      IsRootParametrization i (P.root (P.reflectionPerm a a)) (u (P.reflectionPerm a a)) := by
    let c : b.support := ⟨a, ha⟩
    change IsRootParametrization i (P.root c) (u c) ∧
      IsRootParametrization i (P.root (negative c)) (u (negative c))
    rw [hpos c, hneg c]
    exact ⟨hp c, (hvneg c).1⟩
  have hweyl (a : J) (ha : a ∈ b.support) :
      IsWeylPoint i (rootWeylPoint P u a) (P.reflection a) := by
    let c : b.support := ⟨a, ha⟩
    change IsWeylPoint i (weylPoint (u c) (u (negative c))) (P.reflection c)
    rw [hpos c, hneg c]
    exact (hvneg c).2
  exact ⟨u, hpos, ⟨hG, hmax, hP, hparam, hweyl, isDescendingWords_descWord P b,
    localSplitRankOneNormal k G hG I i hi hmax J P hP b u hparam hweyl⟩⟩

private theorem map_alternatingWord {A B : Type u} (f : A → B) (a b : A) (n : ℕ) :
    (CoxeterSystem.alternatingWord a b n).map f =
      (altLetters (decide (Even n)) n).map (letter (f a) (f b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, ih]
    by_cases h : Even n <;>
      simp [Nat.even_add_one, h, altLetters, letter, -Nat.not_even_iff_odd]

private theorem map_altLetters_swap {A : Type u} (a b : A) (t : Bool) (n : ℕ) :
    (altLetters t n).map (letter b a) = (altLetters (!t) n).map (letter a b) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [altLetters, letter, ih]

/-- The pinned Tits lifts satisfy the braid relations over every field. -/
theorem titsBraid : TitsBraidStatement.{u} := by
  classical
  intro k _ G _ p a b
  have horder := titsBraidExponent_eq_orderOf_reflections p a b
  by_cases hab : a = b
  · subst b
    have hs : p.rootDatum.reflection a * p.rootDatum.reflection a = 1 := by
      apply LinearEquiv.ext
      intro x
      exact p.rootDatum.reflection_same a x
    rw [hs, orderOf_one] at horder
    exact ⟨horder.symm ▸ Nat.zero_lt_one, rfl⟩
  let S := Spec (CommRingCat.of k)
  obtain ⟨I, hI, ⟨t₀⟩⟩ := p.isSplitTorus
  let : Fintype I := Fintype.ofFinite I
  let t : p.torus ≅ splitTorus.commGroupScheme S I := CommGroupScheme.isoOfGroupIso t₀
  let i : splitTorus S I ⟶ G := CommGroupScheme.groupHom t.inv ≫ p.inclusion
  have ht : p.inclusion ≫ (Iso.refl G).hom = CommGroupScheme.groupHom t.hom ≫ i := by
    change p.inclusion ≫ (Iso.refl G).hom = CommGroupScheme.groupHom t.hom ≫
      CommGroupScheme.groupHom t.inv ≫ p.inclusion
    rw [Iso.refl_hom, Category.comp_id, ← Category.assoc]
    change p.inclusion = CommGroupScheme.groupHom (t.hom ≫ t.inv) ≫ p.inclusion
    rw [Iso.hom_inv_id]
    exact (Category.id_comp _).symm
  have hmax : IsMaximalTorus (T := splitTorus.commGroupScheme S I) i :=
    p.isMaximalTorus.precomp_torusIso t.symm
  have hclosed : IsClosedSubgroup i := hmax.2.1
  let := p.isConnectedReductive.smooth
  have hred : IsReductive G := p.isConnectedReductive.isReductive
  have hmaxf := hmax.isFibrewiseMaximalTorus
  obtain ⟨J, P, hP⟩ := localSplitFibrewiseRootDatumExistence k G hred I i hclosed hmaxf
  let : Finite J := hP.finite
  let : P.IsReduced := hP.isReduced
  obtain ⟨E, hE, -⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    p.isConnectedReductive p.isConnectedReductive (isSplitTorus_splitTorus I) p.isSplitTorus
    hmax p.isMaximalTorus (Iso.refl G) t.symm (torusTransport_inverse_square t (Iso.refl G) ht)
    hP.actual_field p.isRootDatum
  let e : RootPairing.Equiv p.rootDatum P := (fieldRealizationEquiv k P).symm.comp E
  let B : P.Base := p.base.map e
  let s : p.base.support ≃ B.support := p.base.supportMapEquiv e
  have hs (c : p.base.support) : (s c : J) = e.indexEquiv c := rfl
  have hroot (c : p.base.support) : splitTorus.exponentCharacter S I (P.root (s c)) =
      characterLattice.congr t (p.rootDatum.root c) := by
    rw [hs]
    change splitTorus.exponentCharacter S I (P.root (E.indexEquiv c)) = _
    rw [← fieldRealization_root, ← E.root_weightMap_apply, hE]
    rfl
  let xp (c : B.support) : Ga k ⟶ G := (p.normalizedSimpleRootParametrizations (s.symm c)).hom
  have hp (c : B.support) : IsRootParametrization i (P.root c) (xp c) := by
    apply isRootParametrization_pinned t ht
    rw [← hroot (s.symm c), Equiv.apply_symm_apply]
  obtain ⟨u, hu, hd⟩ := exists_normalSimpleData_of_pinned_maps hred i hclosed hmaxf hP B xp hp
  have hlift (c : p.base.support) : rootWeylPoint P u (s c) = (p.titsNormalizerPoint c : rationalPoints G) := by
    have hx : u (s c) = (p.normalizedSimpleRootParametrizations c).hom := by
      rw [hu]
      change (p.normalizedSimpleRootParametrizations (s.symm (s c))).hom = _
      rw [Equiv.symm_apply_apply]
    have hneg : IsRootParametrization i (-P.root (s c)) (u (P.reflectionPerm (s c) (s c))) := by
      simpa only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        using (hd.param (s c) (s c).property).2
    have hweyl := hd.weyl (s c) (s c).property
    simp only [rootWeylPoint, hx] at hweyl ⊢
    exact weylPoint_eq_pinned t ht c _ (hroot c) hneg hweyl
  have hinj : (s a : J) ≠ s b := fun heq => hab (s.injective (Subtype.ext heq))
  have hm : p.titsBraidExponent a b =
      braidLength (P.pairingIn ℤ (s a) (s b) * P.pairingIn ℤ (s b) (s a)) := by
    rw [horder, orderOf_reflection_mul_equiv e, ← hs, ← hs]
    exact orderOf_simple_reflection_mul (s a).property (s b).property hinj
  refine ⟨?_, ?_⟩
  · rw [hm]
    exact one_le_braidLength _
  have hPU : PartnerUnique P G i := by
    intro j xp' xm xm' hp' hx hx' hn hn'
    exact localSplitRootPartnerUniqueness k G hred I i hclosed hmaxf J P hP j xp' xm xm' hp' hx hx' hn hn'
  have hB := wordBase_braids_of_partnerUnique hd hPU (s a).property (s b).property hinj
  have hprod (c d : p.base.support) (n : ℕ) : (p.titsAlternatingProduct c d n : rationalPoints G) =
      wordBase (P := P) u ((CoxeterSystem.alternatingWord c d n).map (fun c' => (s c' : J))) := by
    change (normalizerPoints p.inclusion).subtype
        (((CoxeterSystem.alternatingWord c d n).map p.titsNormalizerPoint).prod) = _
    simp only [map_list_prod, wordBase, List.map_map, Function.comp_def, hlift, Subgroup.subtype_apply]
  apply Subtype.ext
  rw [hprod, hprod, map_alternatingWord, map_alternatingWord, hm,
    map_altLetters_swap (s a : J) (s b : J)]
  cases decide (Even (braidLength (P.pairingIn ℤ (s a) (s b) * P.pairingIn ℤ (s b) (s a))))
  · exact hB.symm
  · exact hB

end Langlands.GroupScheme
