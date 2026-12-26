import Langlands.Stabilization.Spectral.LeviHeightActionProof
import Langlands.Stabilization.Spectral.LeviWeylCountProof
import Langlands.Stabilization.Spectral.ProperCoefficientProof
import Langlands.TraceFormula.Ordinary.DiscreteRealization

/-! # The Weyl action on the Levi character dual and ordinary regrouping -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral.LeviWeyl

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre GaloisPointComparison
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi Langlands.TraceFormula.Ordinary
  LeviHeight

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (X : InducingParabolic D M)

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "L" => parabolicLeviRationalImage F X.p X.l
local notation "jA" => AdelicGroupPoints.map F M G (X.l ≫ X.p)
local notation "idG" => MulEquiv.refl (H)
local notation "V" => Fin X.n → ℝ

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem principal_map {N : GroupScheme (Spec (CommRingCat.of F))}
    (j : N ⟶ G) (x : rationalPoints N) :
    rational F G (rationalCoeffEquiv F G (rationalPoints.map j x)) =
      map F N G j (rational F N (rationalCoeffEquiv F N x)) := by
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (rational_naturality F N j) _

omit [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Equality of embedded rational images of two closed connected reductive
subgroups determines an isomorphism over the ambient group. -/
theorem iso_of_principal_eq {N : GroupScheme (Spec (CommRingCat.of F))}
    (hM : IsConnectedReductive M) (hN : IsConnectedReductive N)
    (j : M ⟶ G) (k : N ⟶ G) (hj : IsClosedSubgroup j) (hk : IsClosedSubgroup k)
    (h : ((map F M G j).toMonoidHom.comp (rational F M)).range =
      ((map F N G k).toMonoidHom.comp (rational F N)).range) :
    ∃ e : M ≅ N, e.hom ≫ k = j := by
  have sub {P Q : GroupScheme (Spec (CommRingCat.of F))}
      (hP : IsConnectedReductive P) (p : P ⟶ G) (q : Q ⟶ G) (hq : IsClosedSubgroup q)
      (hpq : ((map F P G p).toMonoidHom.comp (rational F P)).range ≤
        ((map F Q G q).toMonoidHom.comp (rational F Q)).range) :
      SubgroupFunctor.range p ≤ SubgroupFunctor.range q := by
    let := hP.smooth
    let := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ P.X.hom
    apply SubgroupFunctor.range_le_of_dense_rationalPoints (reductiveRationalPointDensity F P hP) hq
    rintro _ ⟨x, rfl⟩
    change rationalPoints P at x
    obtain ⟨y, hy⟩ := hpq (show map F P G p (rational F P (rationalCoeffEquiv F P x)) ∈
      ((map F P G p).toMonoidHom.comp (rational F P)).range from ⟨_, rfl⟩)
    obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F Q).surjective y
    change map F Q G q (rational F Q (rationalCoeffEquiv F Q y)) = _ at hy
    rw [← principal_map, ← principal_map] at hy
    exact ⟨y, (rationalCoeffEquiv F G).injective (rational_injective F G hy)⟩
  have h' := le_antisymm (sub hM j k hk h.le) (sub hN k j hj h.ge)
  exact ⟨hj.sourceIsoOfRangeEq hk h', hj.sourceIsoOfRangeEq_hom_comp hk h'⟩

/-- The chart on the full real dual of the rational characters of the Levi. -/
def heightChart : RealCharacterDual F M ≃ₗ[ℝ] (V) :=
  LinearEquiv.ofBijective ((coordinates X).comp (realCharacterDualMap F M X.P X.l))
    ⟨(InducedInnerProductSesquilinear.coordinateMap_injective X.e).comp
       (InducedInnerProductSesquilinear.realCharacterDualMap_injective X.l X.hπ),
     (InducedInnerProductGram.coordinateMap_surjective X.e).comp
       (InducedInnerProductGram.realCharacterDualMap_surjective_of_levi X.r.isCompatible.levi)⟩

theorem heightChart_log (m : AdelicGroupPoints F M) :
    heightChart X (characterLog F M m) = height X m := by
  rw [height, characterLog_map]
  rfl

/-- Every rational twisted normalizer lifts to the Levi and acts, in the
height chart, by the dual of restriction along this isomorphism. -/
theorem exists_action_on_dual {θ : H ≃* H} (hθ : IsGeometricTwist θ)
    {d : H} (hd : d ∈ twistedNormalizer Γ L θ) :
    ∃ e : M ≅ M, (∀ m, (jA) (map F M M e.hom m) = adjoint θ d ((jA) m)) ∧
      ∀ v, action X θ d (heightChart X v) = heightChart X (realCharacterDualMap F M M e.hom v) := by
  obtain ⟨t, ht⟩ := hθ.1
  obtain ⟨δ, hδ⟩ : ∃ x, rational F G x = d := hd.1
  subst d
  obtain ⟨δ, rfl⟩ := (rationalCoeffEquiv F G).surjective δ
  let d := rational F G (rationalCoeffEquiv F G δ)
  let u := t ≪≫ G.innerIso δ
  let j := X.l ≫ X.p
  have hj : IsClosedSubgroup j :=
    X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  have hact (m) : map F M G (j ≫ u.hom) m = adjoint θ d ((jA) m) := by
    change map F M G (j ≫ t.hom ≫ (G.innerIso δ).hom) m = _
    rw [map_comp_apply_of_hom j, map_comp_apply_of_hom t.hom, map_innerIso_hom, adjoint_apply, ht]
  have hM := X.r.isCompatible.levi.isConnectedReductive
  obtain ⟨e, he⟩ := iso_of_principal_eq hM hM _ j (hj.comp_iso u) hj (by
    change _ = (L)
    refine Eq.trans ?_ hd.2
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, (hact _).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, hact _⟩)
  have he' (m) : (jA) (map F M M e.hom m) = adjoint θ d ((jA) m) := by
    rw [← map_comp_apply_of_hom, he]
    exact hact m
  refine ⟨e, he', fun v => ?_⟩
  obtain ⟨m, hm⟩ := (positiveCentreLogEquiv F M hM).surjective (Multiplicative.ofAdd v)
  rw [positiveCentreLogEquiv_apply] at hm
  change characterLog F M m.val = v at hm
  rw [← hm, ← characterLog_map, heightChart_log, heightChart_log]
  exact (action_spec X (((leviHeightAction X θ hθ).2 d hd).1)).2 _ _ (he' _)

/-- The height operator of a twisted Weyl class, independent of its representative. -/
def classAction {θ : H ≃* H} : TwistedClass Γ L θ → Module.End ℝ (V) :=
  Quotient.lift (fun d : twistedNormalizer Γ L θ => action X θ d.val) fun d e h => by
    change e.val * d.val⁻¹ ∈ L at h
    exact ((action_mul X θ d.val _ h).symm.trans (by rw [inv_mul_cancel_right]))

private theorem ordinary_mem (n : rationalNormalizer Γ L) :
    n.val ∈ twistedNormalizer Γ L idG := by
  obtain ⟨hn, hΓ⟩ := mem_rationalNormalizer_iff.mp n.property
  exact mem_twistedNormalizer_iff.mpr ⟨hΓ, hn⟩

/-- In the ordinary case, take the identity element as base point of the torsor. -/
def ordinaryEquiv : WeylGroup Γ L ≃ TwistedClass Γ L idG :=
  torsorEquiv (Quotient.mk _ ⟨1, ordinary_mem X 1⟩)

theorem ordinaryEquiv_mk (n : rationalNormalizer Γ L) :
    ordinaryEquiv X (n : WeylGroup Γ L) = Quotient.mk _ ⟨n.val, ordinary_mem X n⟩ := by
  rw [ordinaryEquiv, torsorEquiv_apply, weyl_smul_mk, smul_mk]
  exact congrArg (Quotient.mk _) (Subtype.ext (mul_one n.val))

theorem classAction_smul_mk {θ : H ≃* H} (hθ : IsGeometricTwist θ) (n : rationalNormalizer Γ L)
    (d : twistedNormalizer Γ L θ) :
    classAction X (n • (⟦d⟧ : TwistedClass Γ L θ)) =
      action X idG n.val * action X θ d.val := by
  have hn := (leviHeightAction X idG (isGeometricTwist_refl F G)).2 n.val (ordinary_mem X n)
  have hd := (leviHeightAction X θ hθ).2 d.val d.property
  have hu := ((leviHeightAction X θ hθ).2 _ (mul_mem_twistedNormalizer n.2 d.2)).1
  change action X θ (n.val * d.val) = _
  apply hu.unique (action_spec X hu)
  have an := action_spec X hn.1
  have ad := action_spec X hd.1
  refine ⟨fun _ hx => an.1 (ad.1 hx), fun m m' hm => ?_⟩
  obtain ⟨e, he, _⟩ := exists_action_on_dual X hθ d.property
  rw [Module.End.mul_apply, ad.2 m _ (he m)]
  apply an.2
  rw [hm, he, adjoint_apply, adjoint_apply, adjoint_apply, MulEquiv.refl_apply]
  group

/-- The rational normalizer quotient acts on the full Levi height coordinates. -/
def representation : Representation ℝ (WeylGroup Γ L) (V) where
  toFun w := classAction X (ordinaryEquiv X w)
  map_one' := by
    rw [show (1 : WeylGroup Γ L) = ((1 : rationalNormalizer Γ L) : WeylGroup Γ L) from rfl,
      ordinaryEquiv_mk]
    have hu := ((leviHeightAction X idG (isGeometricTwist_refl F G)).2 _ (ordinary_mem X 1)).1
    apply hu.unique (action_spec X hu)
    refine ⟨fun _ hx => hx, fun m m' hm => ?_⟩
    have hj : IsClosedSubgroup (X.l ≫ X.p) :=
      X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
    let := hj.mono
    let : Mono (X.l ≫ X.p).hom.hom := Over.mono_of_mono_left _
    simp only [Subgroup.coe_one, adjoint_apply, MulEquiv.refl_apply, one_mul, inv_one, mul_one] at hm
    have : m' = m := (cancel_mono (X.l ≫ X.p).hom.hom).mp hm
    subst m'
    rfl
  map_mul' w w' := by
    induction w using QuotientGroup.induction_on with
    | «H» n =>
    induction w' using QuotientGroup.induction_on with
    | «H» n' =>
    change classAction X (ordinaryEquiv X ((n * n' : rationalNormalizer Γ L) : WeylGroup Γ L)) =
      classAction X (ordinaryEquiv X n) * classAction X (ordinaryEquiv X n')
    rw [ordinaryEquiv_mk, ordinaryEquiv_mk, ordinaryEquiv_mk]
    exact classAction_smul_mk X (isGeometricTwist_refl F G) n ⟨_, ordinary_mem X n'⟩

theorem representation_mk (n : rationalNormalizer Γ L) :
    representation X (n : WeylGroup Γ L) = action X idG n.val := by
  change classAction X (ordinaryEquiv X (n : WeylGroup Γ L)) = _
  rw [ordinaryEquiv_mk]
  rfl

/-- The Weyl torsor action corresponds to left composition on height operators. -/
theorem classAction_smul {θ : H ≃* H} (hθ : IsGeometricTwist θ) (w : WeylGroup Γ L)
    (q : TwistedClass Γ L θ) :
    classAction X (w • q) = representation X w * classAction X q := by
  induction w using QuotientGroup.induction_on with
  | «H» n =>
  induction q using Quotient.inductionOn with
  | h d =>
  rw [weyl_smul_mk, representation_mk]
  exact classAction_smul_mk X hθ n d

theorem representation_stable (w : WeylGroup Γ L) :
    centralHeights X ≤ (centralHeights X).comap (representation X w - 1) := by
  induction w using QuotientGroup.induction_on with
  | «H» n =>
    rw [representation_mk]
    exact le_comap_action_sub_one X idG n.val

/-- The ordinary determinant computed on the quotient by ambient heights. -/
def weylDet (w : WeylGroup Γ L) : ℝ :=
  quotientDet (centralHeights X) (representation X w - 1) (representation_stable X w)

theorem weylDet_eq (w : WeylGroup Γ L) :
    weylDet X w = (leviDatum X idG).classDet (ordinaryEquiv X w) := by
  induction w using QuotientGroup.induction_on with
  | «H» n =>
    rw [ordinaryEquiv_mk]
    change weylDet X n = (leviDatum X idG).det n.val
    exact quotientDet_congr (centralHeights X) (congrArg (· - 1) (representation_mk X n))
      (representation_stable X n) (le_comap_action_sub_one X idG n.val)

/-- Ordinary regular Weyl elements, tested on the character dual in the parabolic chart. -/
def RegularWeyl := {w : WeylGroup Γ L // weylDet X w ≠ 0}

/-- The ordinary regular Weyl index identifies with the regular classes for the identity twist. -/
def regularEquiv : RegularWeyl X ≃ RegularClass (leviDatum X idG) :=
  (ordinaryEquiv X).subtypeEquiv fun w => by rw [weylDet_eq]

local notation "N₀" => normalizerPoints X.r.data.i
local notation "M₀" => standardLeviPoints X.r.data.i X.r.data.ν X.r.data.J

/-- Cosets of the stabilizer of the standard Levi in the torus normalizer. -/
abbrev AssociateIndex := (N₀) ⧸ (Subgroup.normalizer (M₀ : Set _)).subgroupOf (N₀)

theorem card_associateIndex : Nat.card (AssociateIndex X) = orbitSize X := rfl

private theorem associate_eq_iff (n m : N₀) :
    (QuotientGroup.mk n : AssociateIndex X) = QuotientGroup.mk m ↔
      (M₀).map (MulAut.conj n.val).toMonoidHom = (M₀).map (MulAut.conj m.val).toMonoidHom := by
  have comp (a b : rationalPoints G) :
      ((M₀).map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom =
        (M₀).map (MulAut.conj (a * b)).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext x
    simp [mul_assoc]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.mem_normalizer_iff_map_conj_eq]
  change (M₀).map (MulAut.conj (n.val⁻¹ * m.val)).toMonoidHom = (M₀) ↔ _
  constructor
  · intro h
    have hh := congrArg (Subgroup.map (MulAut.conj n.val).toMonoidHom) h
    rw [comp, mul_inv_cancel_left] at hh
    exact hh.symm
  · intro h
    rw [← comp, ← h, comp, inv_mul_cancel]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.one_mem _)

/-- Actual rational conjugates containing the minimal Levi of the presentation. -/
def SemistandardConjugate :=
  {P : Subgroup (rationalPoints G) // centralizerPoints X.r.data.i ≤ P ∧
    ∃ g : rationalPoints G, P = (M₀).map (MulAut.conj g).toMonoidHom}

/-- The cosets index the semistandard conjugates without multiplicity. -/
def associateEquiv : AssociateIndex X ≃ SemistandardConjugate X := by
  let f : AssociateIndex X → Subgroup (rationalPoints G) :=
    Quotient.lift (fun n : N₀ => (M₀).map (MulAut.conj n.val).toMonoidHom)
      fun n m h => (associate_eq_iff X n m).mp (Quotient.sound h)
  have hf (q : AssociateIndex X) : centralizerPoints X.r.data.i ≤ f q ∧
      ∃ g : rationalPoints G, f q = (M₀).map (MulAut.conj g).toMonoidHom := by
    induction q using QuotientGroup.induction_on with
    | «H» n =>
      refine ⟨fun z hz => ?_, n.val, rfl⟩
      have h := conj_mem_centralizerPoints X.r.data.i ((N₀).inv_mem n.property) hz
      refine ⟨_, centralizerPoints_le_standardLeviPoints _ _ _ h, ?_⟩
      simp [mul_assoc]
  refine Equiv.ofBijective (fun q => (⟨f q, hf q⟩ : SemistandardConjugate X)) ⟨?_, ?_⟩
  · intro q q'
    induction q using QuotientGroup.induction_on with
    | «H» n =>
    induction q' using QuotientGroup.induction_on with
    | «H» m =>
    exact fun he => (associate_eq_iff X n m).mpr (congrArg Subtype.val he)
  · rintro ⟨_, h, g, rfl⟩
    obtain ⟨n, hn, he⟩ := (leviWeylCount X).1 g h
    exact ⟨QuotientGroup.mk (⟨n, hn⟩ : N₀), Subtype.ext he.symm⟩

instance finite_associateIndex : Finite (AssociateIndex X) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_associateIndex]
  intro he
  have hc := (leviWeylCount X).2
  rw [he, zero_mul, zero_mul] at hc
  exact (Nat.ne_of_gt (show 0 < ambientOrder X from Nat.card_pos)) hc

theorem finite_weyl : Finite (WeylGroup Γ L) := by
  apply Nat.finite_of_card_ne_zero
  change normalizerOrder X ≠ 0
  intro he
  have hc := (leviWeylCount X).2
  rw [he, mul_zero] at hc
  exact (Nat.ne_of_gt (show 0 < ambientOrder X from Nat.card_pos)) hc

instance finite_regularWeyl : Finite (RegularWeyl X) := by
  unfold RegularWeyl
  let := finite_weyl X
  infer_instance

instance finite_semistandardConjugate : Finite (SemistandardConjugate X) :=
  Finite.of_equiv _ (associateEquiv X)

theorem regular_coefficient (w : RegularWeyl X) :
    (leviDatum X idG).coefficient (regularEquiv X w).val =
      (orbitSize X : ℝ) * ((internalOrder X : ℝ) * (ambientOrder X : ℝ)⁻¹ *
        |weylDet X w.val|⁻¹) := by
  let q := regularEquiv X w
  let d := q.val.out
  have hd : (⟦d⟧ : TwistedClass Γ L idG) = q.val := Quotient.out_eq q.val
  obtain ⟨hc, hp⟩ := properCoefficient X idG q d hd
  have he : weylDet X w.val = (leviDatum X idG).det d.val := by
    rw [weylDet_eq]
    change (leviDatum X idG).classDet q.val = _
    rw [← hd]
    rfl
  rw [he]
  exact hc.trans (hp leviWeylCount).2

/-- Regroup the ordinary sum for one rational Levi orbit. The summand on
each associate is expressed after transport to the common Weyl index. -/
theorem sum_associates [Fintype (SemistandardConjugate X)] [Fintype (RegularWeyl X)]
    [Fintype (RegularClass (leviDatum X idG))]
    (a : SemistandardConjugate X → RegularWeyl X → ℂ)
    (b : RegularClass (leviDatum X idG) → ℂ)
    (ha : ∀ j w, a j w = b (regularEquiv X w)) :
    (∑ j, ∑ w : RegularWeyl X, ((internalOrder X : ℂ) * (ambientOrder X : ℂ)⁻¹ *
        (↑|weylDet X w.val| : ℂ)⁻¹) * a j w) =
      ∑ q, ((leviDatum X idG).coefficient q.val : ℂ) * b q := by
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (regularEquiv X) _ _ fun w => ?_
  simp only [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, regular_coefficient,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr (associateEquiv X), card_associateIndex]
  push_cast
  ring

end Langlands.Stabilization.Spectral.LeviWeyl
