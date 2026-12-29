import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.Transfer
import Langlands.Stabilization.Elliptic.RepresentativeTransport
import Langlands.Stabilization.Elliptic.SL2.ComparisonProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondence
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Geometry.Building.SimplyConnectedImageNormal
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.Global.Arithmetic.QuadraticCompletionDegrees

/-! # Outer automorphisms and coefficients of the regular elliptic triples of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2
  hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.Generic Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace TransferCoefficient

/-! ### Choices transported along isomorphisms -/

section Transport

universe u

variable {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}

/-- Compose the torus and the derived subgroup of a choice with an isomorphism of groups. -/
def transport (a : Choice k G) (e : G ≅ G') : Choice k G' where
  torus := a.torus
  inclusion := a.inclusion ≫ e.hom
  isMaximal := (IsMaximalTorus.comp_iso_iff a.inclusion e).2 a.isMaximal
  derived := a.derived
  cover := a.cover
  derivedInclusion := a.derivedInclusion ≫ e.hom
  covering := a.covering
  isCover := ⟨IsConnectedReductive.of_iso e.symm a.isCover.isConnectedReductive,
    a.isCover.isDerivedSubgroup.comp_iso e, a.isCover.isSimplyConnectedCover⟩

/-- When the torus is the whole group, the preimage torus maps trivially. -/
theorem scToTorus_eq_zero (a : Choice k G) [IsIso a.inclusion] : a.scToTorus = 0 := by
  have hT : IsTorus a.torus.toGrp := a.isMaximal.1
  let : IsAffineHom a.torus.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have h := a.isCover.isDerivedSubgroup.comp_eq_one (inv a.inclusion)
  apply Additive.toMul.injective
  change subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion = 1
  calc subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion
      = (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion ≫
          a.inclusion) ≫ inv a.inclusion := by
        rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    _ = (subgroupIntersectionFst (a.covering ≫ a.derivedInclusion) a.inclusion ≫
          a.covering) ≫ (a.derivedInclusion ≫ inv a.inclusion) := by
        rw [← subgroupIntersection_condition]
        simp only [Category.assoc]
    _ = 1 := by rw [h]; simp

/-- Hence the coroot image vanishes. -/
theorem corootImage_eq_bot (a : Choice k G) [IsIso a.inclusion] (E : Type u) [Field E]
    [Algebra k E] : a.corootImage E = ⊥ := by
  have hz : a.corootMap E = 0 := by
    ext ν
    change ν ≫ (CommGroupScheme.baseChange (algebraBaseMap k E)).map a.scToTorus = 0
    rw [scToTorus_eq_zero a, Functor.map_zero, Limits.comp_zero]
  simp [Choice.corootImage, hz]

end Transport

/-! ### Relative Tamagawa factors at transported choices -/

section Tau

variable {F : Type} [Field F] [NumberField F]

/-- If the preimage torus maps isomorphically, the dual centre has no fixed characters
and the relative Tamagawa factor is one. -/
theorem groupTau_eq_one {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    [IsIso a.scToTorus] : groupTau a = 1 := by
  have := ComparisonProof.subsingleton_atChoice a
  have := ComparisonProof.subsingleton_fixedDual (centreAction a)
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  unfold groupTau tauOne
  rw [ComparisonProof.card_components_of_subsingleton, SL2CoefficientProof.kerOne_card_eq_one
    (centreAction a) (centreAction_open a)
    (SL2CoefficientProof.isCyclic_of_subsingleton_module _)]
  norm_num

/-- Equivariantly isomorphic representations have the same kernel. -/
theorem ker_eq_of_equiv {Γ M N : Type*} [Group Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (e : M ≃ₗ[ℤ] N)
    (he : ∀ σ x, e (ρ σ x) = τ σ (e x)) : ρ.ker = τ.ker := by
  ext σ
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, h]
    rfl
  · intro h
    refine LinearMap.ext fun x => e.injective ?_
    rw [he, h]
    rfl

/-- When the torus is the whole group, the dual centre is the dual torus. If its fixed
characters form a group of order two and the Galois kernel is that of a quadratic
field, the relative Tamagawa factor is two. -/
theorem groupTau_eq_two {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    [IsIso a.inclusion] (E : Quadratics F)
    (hker : (torusAction a).ker = E.val.fixingSubgroup)
    (hcard : Nat.card (fixedDual (torusAction a)) = 2) : groupTau a = 2 := by
  let e := (a.corootImage (AlgebraicClosure F)).quotEquivOfEqBot
    (corootImage_eq_bot a (AlgebraicClosure F))
  have he : ∀ σ x, e (centreAction a σ x) = torusAction a σ (e x) := by
    intro σ x
    obtain ⟨ν, rfl⟩ := (a.corootImage (AlgebraicClosure F)).mkQ_surjective x
    rfl
  have hc : Nat.card (fixedDual (centreAction a)) = 2 := by
    rw [← Nat.card_congr (ComparisonProof.fixedDualCongr e he).toEquiv, hcard]
  have : Finite (fixedDual (centreAction a)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  have hk : (centreAction a).ker = E.val.fixingSubgroup := (ker_eq_of_equiv e he).trans hker
  unfold groupTau tauOne
  rw [ComparisonProof.card_components_of_finite, hc, SL2CoefficientProof.kerOne_card_eq_one
    (centreAction a) (centreAction_open a)
    (SL2CoefficientProof.isCyclic_of_ker E.val E.property _ hk)]
  norm_num

end Tau

/-! ### Rational points -/

section Points

variable {F : Type} [Field F] [NumberField F]

/-- A number field has a nonsquare. -/
theorem exists_not_isSquare : ∃ d : F, ¬ IsSquare d := by
  obtain ⟨d, hd, -, -⟩ := Langlands.Global.exists_nonsquare_near_neg_one (F := F) ∅
  exact ⟨d, fun ⟨r, hr⟩ => hd r (by rw [hr, sq])⟩

/-- For a nonsquare `d`, the trace `2(1 + d)/(1 - d)` is elliptic. -/
theorem nonempty_ellipticTrace : Nonempty (EllipticTrace F) := by
  obtain ⟨d, hd⟩ := exists_not_isSquare (F := F)
  have h1 : (1 : F) - d ≠ 0 := fun h => hd ⟨1, by linear_combination -h⟩
  have ht : (2 * (1 + d) / (1 - d)) * (1 - d) = 2 * (1 + d) := div_mul_cancel₀ _ h1
  refine ⟨⟨2 * (1 + d) / (1 - d), fun ⟨r, hr⟩ => hd ⟨r * (1 - d) / 4, ?_⟩⟩⟩
  symm
  calc r * (1 - d) / 4 * (r * (1 - d) / 4) = (r * r) * (1 - d) ^ 2 / 16 := by ring
    _ = ((2 * (1 + d) / (1 - d)) ^ 2 - 4) * (1 - d) ^ 2 / 16 := by rw [← hr]
    _ = ((2 * (1 + d) / (1 - d)) * (1 - d)) ^ 2 / 16 - (1 - d) ^ 2 / 4 := by ring
    _ = d := by rw [ht]; ring

/-- For a nonsquare `d`, the point `((1 + d) + 2η)/(1 - d)` of the norm-one torus
is regular. -/
theorem nonempty_regularPoints {d : F} (hd : ¬ IsSquare d) : Nonempty (RegularPoints d) := by
  have h1 : (1 : F) - d ≠ 0 := fun h => hd ⟨1, by linear_combination -h⟩
  let z : Extension d := ⟨(1 + d) / (1 - d), 2 / (1 - d)⟩
  let w : Extension d := ⟨(1 + d) / (1 - d), -(2 / (1 - d))⟩
  have hzw : z * w = 1 := by
    ext
    · simp [z, w, QuadraticAlgebra.re_one]
      field_simp
      ring
    · simp [z, w, QuadraticAlgebra.im_one]
      ring
  let u : (Extension d)ˣ := Units.mkOfMulEqOne z w hzw
  have hu : u ∈ Torus d := by
    rw [MonoidHom.mem_ker]
    ext
    simp [u, z, norm_eq, QuadraticAlgebra.norm_def]
    field_simp
    ring
  exact ⟨⟨⟨u, hu⟩, by simp [u, z, h1]⟩⟩

end Points

/-! ### Orders of the outer groups -/

section Out

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The identity triple has trivial outer group: the pair of the unit is the image
of exactly one class. -/
theorem card_out_neutral (hP : EndoscopicPairCorrespondenceStatement)
    (hq : IsQuasiSplit (group F)) (hsc : ∀ a : Choice F (group F), IsSimplyConnected a.derived)
    {e : EllipticTrace F ≃ StrongClass F (group F)} {M : DualModel F (group F) L}
    {A : GaloisEllipticTriple F L} (N : NeutralTransfer e M A) : Nat.card A.D.Out = 1 := by
  obtain ⟨t⟩ := nonempty_ellipticTrace (F := F)
  let q : RegularPair F (group F) := ⟨e t, 1⟩
  have hz : ComesFrom M A (N.classes t) q := (N.pair t q).2 ⟨rfl, rfl⟩
  obtain ⟨-, -, -, hcard, -⟩ := hP M hq hsc q A (N.classes t) hz
  rw [← hcard]
  have hfib : PairFibre M A q ≃ {s : EllipticTrace F // s = t} :=
    (N.classes.subtypeEquiv (p := fun s => ComesFrom M A (N.classes s) q)
      fun _ => Iff.rfl).symm.trans (Equiv.subtypeEquivRight fun s => by
        rw [N.pair s q]
        constructor
        · rintro ⟨h, -⟩
          exact e.injective h.symm
        · rintro rfl
          exact ⟨rfl, rfl⟩)
  rw [Nat.card_congr hfib]
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩, ⟨⟨t, rfl⟩⟩⟩

/-- The torus triple has outer group of order two: a pair with nontrivial Kottwitz
element is the image of the two inverse points of one trace. -/
theorem card_out_torus (hP : EndoscopicPairCorrespondenceStatement)
    (hq : IsQuasiSplit (group F)) (hsc : ∀ a : Choice F (group F), IsSimplyConnected a.derived)
    {I : TraceIndex p} {e : EllipticTrace F ≃ StrongClass F (group F)}
    {M : DualModel F (group F) L} {A : GaloisEllipticTriple F L} {E : Quadratics F}
    (hk : ∀ z : RegularPoints (p E).d, Nat.card (kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) = 2)
    (T : TorusTransfer I e M A E) : Nat.card A.D.Out = 2 := by
  obtain ⟨z⟩ := nonempty_regularPoints (p E).nonsquare
  obtain ⟨κ, hκ⟩ : ∃ κ : kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a, κ ≠ 1 := by
    obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 (hk z)
    by_cases hx : x = 1
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  let q : RegularPair F (group F) := ⟨e (I.tr ⟨E, z⟩), κ⟩
  have hz : ComesFrom M A (T.classes z) q := (T.pair z q).2 ⟨rfl, hκ⟩
  obtain ⟨-, -, -, hcard, -⟩ := hP M hq hsc q A (T.classes z) hz
  rw [← hcard]
  obtain ⟨w, -, hwz, hfib⟩ := I.fibre E z
  have hfib' : PairFibre M A q ≃ ({z, w} : Set (RegularPoints (p E).d)) :=
    (T.classes.subtypeEquiv (p := fun v => ComesFrom M A (T.classes v) q)
      fun _ => Iff.rfl).symm.trans (Equiv.subtypeEquivRight fun v => by
        rw [T.pair v q, Set.mem_insert_iff, Set.mem_singleton_iff]
        change (e (I.tr ⟨E, z⟩) = e (I.tr ⟨E, v⟩) ∧ κ ≠ 1) ↔ _
        rw [e.injective.eq_iff, eq_comm (a := I.tr ⟨E, z⟩), hfib]
        simp [hκ])
  rw [Nat.card_congr hfib', Nat.card_coe_set_eq, Set.ncard_pair hwz.symm]

end Out

/-! ### The coefficients -/

section Coefficients

variable {F : Type} [Field F] [NumberField F]

/-- The split group as its own quasi-split inner form, with a given maximal torus. -/
def splitSetting (a : Choice F (group F)) (hq : IsQuasiSplit (group F))
    (hsc : IsSimplyConnected a.derived) : RegularSetting F (group F) where
  J := group F
  e := InnerIdentification.refl _
  a := a
  quasi := hq
  reductive := a.isCover.isConnectedReductive
  sc := hsc

end Coefficients

end TransferCoefficient

open TransferCoefficient in
/-- The orders of the outer groups and the coefficients of the identity and torus
triples, for every classification of the triples meeting the regular locus, given the
coefficient formula, the correspondence of regular pairs and the strong index. The
torus realization is the proved statement `realization`. -/
theorem coefficients_of (hC : RegularCoefficientStatement)
    (hP : EndoscopicPairCorrespondenceStatement) (hS : StrongIndexStatement)
    (F : Type) [Field F] [NumberField F]
    (p : ∀ E : Quadratics F, Presentation E) (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) (M : DualModel F (group F) L)
    (R : TripleSection F L) (B : TransferIndex I e M R) :
    (let i := B.index none
     Nat.card i.val.D.Out = 1 ∧ (R.coeff i).G.tau = 1 ∧
       (R.coeff i).H.tau = 1 ∧ i.val.D.value (R.coeff i) = 1) ∧
    ∀ (E : Quadratics F) (D : TorusDatum E),
      let i := B.index (some E)
      Nat.card i.val.D.Out = 2 ∧ (R.coeff i).G.tau = 1 ∧
        (R.coeff i).H.tau = 2 ∧
        i.val.D.value (R.coeff i) = D.iota ∧ D.iota = 1 / 4 := by
  obtain ⟨hq, -, hmod⟩ := realization F
  obtain ⟨-, hsc, hk⟩ := hS F p I
  obtain ⟨d, hd⟩ := exists_not_isSquare (F := F)
  let : Fact (¬ IsSquare d) := ⟨hd⟩
  obtain ⟨m⟩ := (hmod d).1
  let S := splitSetting m.choice hq (hsc m.choice).1
  have hτ : groupTau S.a = 1 := by
    have := (hsc m.choice).2
    exact groupTau_eq_one m.choice
  have hC' := fun A => ((hC S ⟨M⟩).2 A).2
  refine ⟨?_, fun E D => ?_⟩
  · intro i
    let b := transport m.choice B.neutral.iso
    have : IsIso (b.covering ≫ b.derivedInclusion) := by
      dsimp [b, transport, TorusModel.choice]
      infer_instance
    have := isIso_scToTorus_of_isIso b this
    obtain ⟨hG, hH, -, -, -⟩ := hC' i.val (R.coeff i) b
    have hO := card_out_neutral hP hq (fun a => (hsc a).1) B.neutral
    have hb : groupTau b = 1 := groupTau_eq_one b
    refine ⟨hO, hG.trans hτ, hH.trans hb, ?_⟩
    unfold ExtensionDatum.value
    rw [hG, hH, hτ, hb, hO]
    norm_num
  · intro i
    let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    obtain ⟨m'⟩ := (hmod (p E).d).1
    have hT : IsTorus (schemeTorus (p E).d).toGrp := m'.maximal.1
    let b := transport (wholeTorusChoice F (schemeTorus (p E).d) hT) (B.torus E).iso
    have : IsIso b.inclusion := by
      dsimp [b, transport, wholeTorusChoice]
      infer_instance
    obtain ⟨hG, hH, -, -, -⟩ := hC' i.val (R.coeff i) b
    have hk' : ∀ z : RegularPoints (p E).d,
        Nat.card (kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) = 2 := fun z =>
      (hk E z _ ((e (I.tr ⟨E, z⟩)).property.choose_spec.trans
        ((he _).trans (I.cl_spec E z)))).2
    have hO := card_out_torus hP hq (fun a => (hsc a).1) hk' (B.torus E)
    have hker : (torusAction b).ker = E.val.fixingSubgroup :=
      (normOne_comparison F E (p E) m' D).1
    have hcard : Nat.card (fixedDual (torusAction b)) = 2 := by
      obtain ⟨-, -, -, hbij, hc, -⟩ :=
        normOne_kottwitzGroup F (p E).d m'.choice (Iso.refl _) ((hmod (p E).d).2 m')
      exact (Nat.card_eq_of_bijective _ hbij).trans hc
    have hb : groupTau b = 2 := groupTau_eq_two b E hker hcard
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc, -⟩ :=
      (sl2Coefficient E.val E.property).2 D.data D.coordinates
    have hiota : D.iota = 1 / 4 := hkc
    refine ⟨hO, hG.trans hτ, hH.trans hb, ?_, hiota⟩
    rw [hiota]
    unfold ExtensionDatum.value
    rw [hG, hH, hτ, hb, hO]
    norm_num

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
