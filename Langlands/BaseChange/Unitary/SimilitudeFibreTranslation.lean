import Langlands.BaseChange.Unitary.SimilitudeStabilizerCoordinates
import Langlands.BaseChange.Unitary.SimilitudeSupportedObstruction
import Langlands.BaseChange.Unitary.SimilitudeTwistedLiftCountProof
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryClassCoordinates

/-! # Translation of the adelic fibre in Gram coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private theorem translation_equiv {X A : Type} [Group A] (q : X → A)
    (hq : Function.Injective q) (u : A)
    (h : ∀ x, ∃ y, q y = u * q x) (hi : ∀ x, ∃ y, q y = u⁻¹ * q x) :
    ∃ e : X ≃ X, ∀ x, q (e x) = u * q x := by
  choose f hf using h
  choose g hg using hi
  exact ⟨⟨f, g, fun x => hq (by rw [hg, hf, inv_mul_cancel_left]),
    fun x => hq (by rw [hf, hg, mul_inv_cancel_left])⟩, hf⟩

section Abstract

variable {X : Type} [Group X] {Γ : Subgroup X} {θ : X →* X} {p : X → Prop}
  {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
  [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}

local notation "Z" => Quotient (similitudeTwistedClassSetoid ⊤ θ p)
local notation "cl[" y "," hy "]" => (Quotient.mk _ ⟨y, hy⟩ : Z)
local notation "mk[" u "]" => (QuotientGroup.mk u : SimilitudeAdelicNormCohomology k K P)
local notation "π" => normObstructionQuotient k K P
local notation "Q" => SimilitudeAdelicNormCohomology k K P
local notation "symb" => similitudeObstructionOfIdele k K P

private theorem translate_obstruction (a : SimilitudeNormCohomologyMaps k K P M n l)
    (R : X → Q → Prop) (away : X → X → Prop) (supp : Ideles K → Prop)
    (inv : X → X → Ideles K → Prop) (h : HasTwistedObstruction Γ θ p a R)
    (unique : ∀ y c d, R y c → R y d → c = d)
    (rel : ∀ y z c d u, R y c → R z d → away y z → supp u → inv y z u → π d = symb u * π c)
    (localize : ∀ y z c d u, R y c → R z d → supp u → d = mk[u] * c → away y z ∧ inv y z u)
    (move : 2 ∣ n → 2 ∣ l → ∀ b : a.upperCocentre.ker, ∃ u : Ideles K,
      supp u ∧ symb u = b.val ∧ ∀ v ∈ ({u, u⁻¹} : Set (Ideles K)), ∀ (y : X) (c : Q),
        p y → R y c → ∃ z, p z ∧ R z (mk[v] * c)) :
    ∃ o : Z → a.upperCocentre.ker,
      (∀ y (hy : p y), Nonempty (SimilitudeRationalLifts Γ θ y ≃
        Fin (if o cl[y,hy] = 1 then Nat.card a.localization.ker else 0))) ∧
      (∀ y z (hy : p y) (hz : p z) u, away y z → supp u → inv y z u →
        (o cl[z,hz]).val = symb u * (o cl[y,hy]).val) ∧
      (2 ∣ n → 2 ∣ l → ∀ b : a.upperCocentre.ker, ∃ e : Z ≃ Z,
        (∀ x, o (e x) = b * o x) ∧ ∀ y (hy : p y), ∃ (z : X) (hz : p z) (u : Ideles K),
          e cl[y,hy] = cl[z,hz] ∧ away y z ∧ supp u ∧ inv y z u ∧ symb u = b.val) := by
  obtain ⟨q, o, hq, ho, hc⟩ := h
  refine ⟨o, hc, ?_, ?_⟩
  · intro y z hy hz u haway hu hv
    rw [ho, ho]
    exact rel y z _ _ u (hq y hy) (hq z hz) haway hu hv
  · intro hn hl b
    obtain ⟨u, hu, hb, hv⟩ := move hn hl b
    have hmove (v : Ideles K) (hmem : v ∈ ({u, u⁻¹} : Set (Ideles K))) (x : Z) :
        ∃ z : Z, q.adelic z = mk[v] * q.adelic x := by
      refine Quotient.inductionOn x fun y => ?_
      obtain ⟨z, hz, hz'⟩ := hv v hmem y.val _ y.property (hq y.val y.property)
      exact ⟨cl[z,hz], unique _ _ _ (hq z hz) hz'⟩
    obtain ⟨e, he⟩ := translation_equiv q.adelic q.adelic_injective mk[u]
      (hmove u (by simp)) (hmove u⁻¹ (by simp))
    refine ⟨e, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change (o (e x)).val = b.val * (o x).val
      rw [ho, ho, he, map_mul, normObstructionQuotient_mk, hb]
    · intro y hy
      obtain ⟨⟨z, hz⟩, hez⟩ := Quotient.exists_rep (e cl[y,hy])
      have he' : q.adelic cl[z,hz] = mk[u] * q.adelic cl[y,hy] :=
        (congrArg q.adelic hez).trans (he _)
      have ht' := localize y z _ _ u (hq y hy) (hq z hz) hu he'
      exact ⟨z, hz, u, hez.symm, ht'.1, hu, ht'.2, hb⟩

end Abstract

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "Y" => normOneSubgroup k H
local notation "Γ" => rationalNormOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "p[" g "]" => fun x : Y => IsSimilitudeAdelicNormClass j τ l g x.val
local notation "ι" => Algebra.ofId k (Adeles k)
local notation "er" => normQuotientEquivRational k K P
local notation "ea" => normQuotientEquivAdelic k K P

variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

local notation "Ref" => GramReference (R := k) (K := K) C.centralizer D.generator l

local notation "A" => Adeles k
local notation "π" => normObstructionQuotient k K P
local notation "Z" => SimilitudeTwistedAdelicClasses D g
local notation "cl[" y "," hy "]" => (Quotient.mk _ ⟨y, hy⟩ : Z)
local notation "supp[" u "]" => IsSimilitudeIdeleAt k K D.v₁ u
local notation "mk[" u "]" => (QuotientGroup.mk u : SimilitudeAdelicNormCohomology k K P)
local notation "co[" r "," y "," c "]" => IsTwistedGramCoordinate ((r).map ι) (E[A] (y).val) ((ea).symm c)

/-- The support and realization properties needed to translate the twisted fibre. -/
def HasStabilizerTranslation (a : SimilitudeNormCohomologyMaps k K P M n l) : Prop :=
  2 ∣ n → 2 ∣ l → ∀ b : a.upperCocentre.ker, ∃ u : Ideles K,
    supp[u] ∧ similitudeObstructionOfIdele k K P u = b.val ∧
    ∀ (r : Ref), ResolutionDescent k K P L A D.generator l →
    ∀ v ∈ ({u, u⁻¹} : Set (Ideles K)), ∀ (y : Y) (c : SimilitudeAdelicNormCohomology k K P),
      p[g] y → co[r,y,c] → ∃ z : Y, p[g] z ∧ co[r,z,mk[v] * c]

variable [Algebra.IsPushout k M K P]

private theorem relative_obstruction (a : SimilitudeNormCohomologyMaps k K P M n l)
    (r : Ref) {y z : Y} {c d : SimilitudeAdelicNormCohomology k K P}
    (hy' : co[r,y,c]) (hz' : co[r,z,d]) {u : Ideles K}
    (haway : SimilitudeSameAwayFromStabilizer D y z) (hu : supp[u])
    (hv : IsSimilitudeStabilizerInvariant D K P C y z
      (QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K D.v₁ u))) :
    π d = similitudeObstructionOfIdele k K P u * π c := by
  have h₁ := (sameAwayFromStabilizer_iff D C (x := y) (y := z) hy' hz').mp haway
  have h₂ := (stabilizerInvariant_iff D C (y := y) (z := z) hy' hz' _).mp hv
  have he := obstruction_mul_of_supported_change a hu _ _ h₁ h₂
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at he
  exact he


private theorem translation_locals {y z : Y} {c d : SimilitudeAdelicNormCohomology k K P}
    (r : Ref) (hy : co[r,y,c]) (hz : co[r,z,d]) {u : Ideles K} (hu : supp[u])
    (he : d = mk[u] * c) : SimilitudeSameAwayFromStabilizer D y z ∧
      IsSimilitudeStabilizerInvariant D K P C y z
        (QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K D.v₁ u)) := by
  subst d
  constructor
  · apply (sameAwayFromStabilizer_iff D C (x := y) (y := z) hy hz).mpr
    intro w hw
    rw [map_mul, map_mul, normQuotientMap_eq_one_away P hu w hw]
    exact (one_mul (normQuotientMap (adeleProjection k w) ((ea).symm c))).symm
  · apply (stabilizerInvariant_iff D C (y := y) (z := z) hy hz _).mpr
    rw [map_mul, map_mul, map_mul]
    exact congrArg (· * _) (normQuotientMap_adelic_finite k K P D.v₁ u)

theorem fibreObstruction_of_translation (a : SimilitudeNormCohomologyMaps k K P M n l)
    (ht : HasStabilizerTranslation D C a) : Nonempty (SimilitudeFibreObstruction D K P g C a) := by
  by_cases h : ∃ y : Y, p[g] y
  · obtain ⟨y₀, hy₀⟩ := h
    obtain ⟨hk, ha, ⟨r⟩⟩ := exists_twistedGramReference D C (y := y₀) hy₀
    have unique (y : Y) (c d : SimilitudeAdelicNormCohomology k K P)
        (hy : co[r,y,c]) (hz : co[r,y,d]) : c = d := by
      apply (ea).symm.injective
      exact (IsTwistedGramCoordinate.isTwistedConjugate_iff C.involutionNorm D.cyclic ha
        hy hz).mp ⟨1, Subgroup.one_mem _, by simp; exact map_one _⟩
    obtain ⟨o, hc, hr, hv⟩ := translate_obstruction a (fun y c => co[r,y,c])
      (SimilitudeSameAwayFromStabilizer D) (IsSimilitudeIdeleAt k K D.v₁)
      (fun y z u => IsSimilitudeStabilizerInvariant D K P C y z
        (QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K D.v₁ u)))
      (exists_twistedObstruction D C a r hk ha) unique
      (fun y z _ _ _ hy hz => relative_obstruction D C a r (y := y) (z := z) hy hz)
      (fun y z _ _ _ hy hz => translation_locals D C (y := y) (z := z) r hy hz)
      (fun hn hl b => (ht hn hl b).imp fun _ h => ⟨h.1, h.2.1, h.2.2 r ha⟩)
    refine ⟨⟨o, ?_, similitudeOrdinaryLiftCount D C a, ?_, ?_⟩⟩
    · with_reducible exact hc
    · with_reducible exact hr
    · dsimp only [SimilitudeTwistedAdelicClasses]
      with_reducible exact hv
  · refine ⟨⟨fun _ => 1, fun y hy => (h ⟨y, hy⟩).elim, similitudeOrdinaryLiftCount D C a,
      fun y _ hy => (h ⟨y, hy⟩).elim, ?_⟩⟩
    dsimp only [SimilitudeTwistedAdelicClasses]
    intro _ _ b
    exact ⟨Equiv.refl _, fun x => Quotient.inductionOn x (fun y => (h ⟨y.val, y.property⟩).elim),
      fun y hy => (h ⟨y, hy⟩).elim⟩

end Langlands.BaseChange.Unitary
