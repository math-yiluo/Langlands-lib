import Langlands.AbelianScheme.IntegralInverseIsogeny
import Langlands.AbelianScheme.Tate.AwayWeilReflection
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricRank
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Degrees from integral away Weil pairings -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "nMul[" n ", " M "]" => AddMonoidHom.range (n • AddMonoidHom.id M)

namespace Langlands.AbelianScheme.Tate

open GroupScheme.Tate

variable {S : Scheme.{u}} {p : ℕ} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
variable (A : AbelianScheme S) (s : Spec (CommRingCat.of Ω) ⟶ S)

local notation "Away" => (fun n : ℕ => Nat.Coprime n p)
local notation "T" => Over.mk s

/-- Evaluation identifies reduction of the integral away Tate group modulo
an away level with the actual geometric torsion at that level. -/
def awayLevelQuotientEquiv (n : Index Away) :
    (AwayAt A s p ⧸ nMul[n.val, AwayAt A s p]) ≃+
      GroupScheme.Tate.Level A.toGrp T n.val := by
  let e := GroupScheme.Tate.evaluation A.toGrp T Away n
  have he : nMul[n.val, AwayAt A s p] = e.ker := by
    ext x
    change (∃ y : AwayAt A s p, n.val • y = x) ↔ e x = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_nsmul]
      exact level_nsmul_eq_zero A.toGrp T n.val (e y)
    · exact integral_exists_nsmul_of_evaluation_eq_zero
        (fun {_ _} a b => a.mul_left b) A.toGrp T n x
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective e (away_evaluation_surjective_at A s n))

@[simp]
theorem awayLevelQuotientEquiv_mk (n : Index Away) (x : AwayAt A s p) :
    awayLevelQuotientEquiv A s n (QuotientAddGroup.mk x) =
      GroupScheme.Tate.evaluation A.toGrp T Away n x := rfl

variable {A} {B : AbelianScheme S}

/-- With an invertible positive common inverse multiplier, the native rank of
an actual isogeny is the cardinality of its kernel on that torsion level. -/
theorem finrank_eq_card_levelKernel (f : A ⟶ B) (r : B ⟶ A) {n : ℕ} (hn : 0 < n)
    (hu : IsUnit (n : Γ(S, ⊤)))
    (hfr : f ≫ r = n • 𝟙 A) (hrf : r ≫ f = n • 𝟙 B) :
    (hom f).finrank ((s ≫ unitSection B) (IsLocalRing.closedPoint Ω)) =
      Nat.card (levelMap T (groupHom f) n).ker := by
  let d : Rationalization.IntegralInverseData A B :=
    ⟨n, Nat.cast_ne_zero.mpr hn.ne', f, r, by simpa using hfr, by simpa using hrf⟩
  obtain ⟨hf, he, -⟩ := integralInverseData_finiteEtaleIsogenies d
    (by change (0 : ℤ) < (n : ℤ); exact_mod_cast hn) (by simpa [d] using hu)
  let : IsFinite (hom f) := hf.1
  let : Etale (hom f) := he
  let t := s ≫ unitSection B
  have hgr : groupHom f ≫ groupHom r = GroupScheme.multiplication A.toGrp (n : ℤ) :=
    (congrArg groupHom hfr).trans (Tate.groupHom_nsmul_id A n)
  have hlevel {x : T ⟶ A.X} (hx : x ≫ (groupHom f).hom.hom = 1) :
      x ∈ levelGroup A.toGrp T n := by
    rw [mem_levelGroup, ← zpow_natCast, ← GroupScheme.points_multiplication, ← hgr]
    change x ≫ (groupHom f).hom.hom ≫ (groupHom r).hom.hom = 1
    rw [← Category.assoc, hx, MonObj.one_comp]
  let e : {z : Spec (CommRingCat.of Ω) ⟶ A.X.left // z ≫ hom f = t} ≃
      (levelMap T (groupHom f) n).ker := {
    toFun := fun z => by
      let x : T ⟶ A.X := Over.homMk z.val (by
        rw [← Over.w (groupHom f).hom.hom, ← Category.assoc, z.property]
        simp [t, unitSection_comp])
      have hx : x ≫ (groupHom f).hom.hom = 1 := by
        apply Over.OverMorphism.ext
        exact z.property
      exact ⟨Additive.ofMul ⟨x, hlevel hx⟩, by
        change levelMap T (groupHom f) n (Additive.ofMul ⟨x, hlevel hx⟩) = 0
        exact Subtype.ext hx⟩
    invFun := fun x => ⟨(Additive.toMul x.val).val.left, by
      exact congrArg (fun q : T ⟶ B.X => q.left)
        (congrArg (fun y : GroupScheme.Tate.Level B.toGrp T n => (Additive.toMul y).val)
          x.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Langlands.AlgebraicGeometry.FiniteEtale.natCard_lifts_eq_finrank (hom f) t
    (IsLocalRing.closedPoint Ω)).symm.trans (Nat.card_congr e)

/-- Classes of right vectors whose pairing with every left vector is divisible
by the level. For a biadditive pairing this is the right radical of its
reduction modulo the level. -/
def RightRadicalMod {R : Type v} [AddCommGroup R] {Z : Type w} [AddCommGroup Z]
    (b : R → R → Z) (n : ℕ) :=
  {y : R ⧸ nMul[n, R] // ∃ y₀ : R, QuotientAddGroup.mk y₀ = y ∧
    ∀ x : R, ∃ t : Z, n • t = b x y₀}

#print axioms awayLevelQuotientEquiv_mk
#print axioms finrank_eq_card_levelKernel

end Langlands.AbelianScheme.Tate

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open GroupScheme.Tate
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {p : ℕ} {A : AbelianScheme S}
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

local notation "Away" => (fun n : ℕ => Nat.Coprime n p)
local notation "T" => Over.mk s
local notation "DA" => W.dual P
local notation "I" => integralWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
  W.evaluation compatibility T Away

/-- Vanishing of a homomorphism on a torsion coordinate is detected by
divisibility of its integral Weil pairings with all vectors. -/
theorem DualWitness.awayLevelMap_eq_zero_iff_weil (f : A ⟶ DA)
    (n : Index Away) (hn : (n.val : Ω) ≠ 0) (y : Tate.AwayAt A s p) :
    levelMap T (groupHom f) n.val (GroupScheme.Tate.evaluation A.toGrp T Away n y) = 0 ↔
      ∀ x : Tate.AwayAt A s p, ∃ t : TateTwist.Divisibility.Away Γ((T).left, ⊤) p,
        n.val • t = I x (Tate.map T Away f y) := by
  rw [← evaluation_map]
  constructor
  · intro hy x
    obtain ⟨w, hw⟩ := integral_exists_nsmul_of_evaluation_eq_zero
      (fun {_ _} a b => a.mul_left b) (DA).toGrp T n _ hy
    exact ⟨I x w, (map_nsmul (I x) n.val w).symm.trans (congrArg (I x) hw)⟩
  · intro h
    refine (geometricFiniteWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      compatibility S A W.hasDual W.geometry W.inverseBundle W.evaluation
      Ω s n.val hn).2 _ ?_
    intro x'
    obtain ⟨x, rfl⟩ := Tate.away_evaluation_surjective_at A s n x'
    obtain ⟨t, ht⟩ := h x
    have he := evaluation_integralWeilValue P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
      W.evaluation compatibility T Away n x (Tate.map T Away f y)
    exact he.symm.trans (by
      change TateTwist.Divisibility.evaluation Γ((T).left, ⊤) Away n
        (I x (Tate.map T Away f y)) = 0
      rw [← ht, map_nsmul]
      exact TateTwist.level_nsmul_eq_zero _ n.val _)

/-- Given a common inverse multiplier and an integral model of the Weil
pairing, the geometric rank is the size of the right radical of the
reduction of the model pairing. -/
theorem DualWitness.finrank_eq_card_rightRadicalMod (f : A ⟶ DA) (r : DA ⟶ A)
    (n : Index Away) (hu : IsUnit (n.val : Γ(S, ⊤)))
    (hfr : f ≫ r = n.val • 𝟙 A) (hrf : r ≫ f = n.val • 𝟙 DA)
    {R : Type v} [AddCommGroup R] {Z : Type w} [AddCommGroup Z] (b : R → R → Z)
    (e : R ≃+ Tate.AwayAt A s p) (eZ : Z ≃+ TateTwist.Divisibility.Away Γ((T).left, ⊤) p)
    (hb : ∀ x y, eZ (b x y) = I (e x) (Tate.map T Away f (e y))) :
    (hom f).finrank ((s ≫ unitSection DA) (IsLocalRing.closedPoint Ω)) =
      Nat.card (Tate.RightRadicalMod b n.val) := by
  have hn : (n.val : Ω) ≠ 0 := by
    exact IsUnit.ne_zero (by
      simpa only [map_natCast] using
        (hu.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom)
  let eₙ : R ⧸ nMul[n.val, R] ≃+ GroupScheme.Tate.Level A.toGrp T n.val :=
    (QuotientAddGroup.congr (nMul[n.val, R]) (nMul[n.val, Tate.AwayAt A s p]) e (by
      ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨e z, (map_nsmul e n.val z).symm⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨w, rfl⟩ := e.surjective z
        exact ⟨n.val • w, ⟨w, rfl⟩, map_nsmul e n.val w⟩)).trans
      (Tate.awayLevelQuotientEquiv A s n)
  have heₙ (y : R) : eₙ (QuotientAddGroup.mk y) =
      GroupScheme.Tate.evaluation A.toGrp T Away n (e y) := rfl
  let E : Tate.RightRadicalMod b n.val ≃ (levelMap T (groupHom f) n.val).ker :=
    Equiv.subtypeEquiv eₙ.toEquiv fun q => by
      change (∃ y : R, QuotientAddGroup.mk y = q ∧ ∀ x : R, ∃ t : Z, n.val • t = b x y) ↔
        levelMap T (groupHom f) n.val (eₙ q) = 0
      constructor
      · rintro ⟨y, rfl, hy⟩
        rw [heₙ, W.awayLevelMap_eq_zero_iff_weil P compatibility s f n hn]
        intro x
        obtain ⟨x₀, rfl⟩ := e.surjective x
        obtain ⟨t, ht⟩ := hy x₀
        exact ⟨eZ t, by rw [← map_nsmul, ht, hb]⟩
      · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        rw [heₙ, W.awayLevelMap_eq_zero_iff_weil P compatibility s f n hn]
        intro hy
        refine ⟨y, rfl, fun x => ?_⟩
        obtain ⟨t, ht⟩ := hy (e x)
        refine ⟨eZ.symm t, eZ.injective ?_⟩
        rw [map_nsmul, AddEquiv.apply_symm_apply, ht, hb]
  exact (Tate.finrank_eq_card_levelKernel s f r n.property.1 hu hfr hrf).trans
    (Nat.card_congr E.symm)

#print axioms DualWitness.awayLevelMap_eq_zero_iff_weil
#print axioms DualWitness.finrank_eq_card_rightRadicalMod

end Langlands.AbelianScheme.PolarizedFiniteLevel
