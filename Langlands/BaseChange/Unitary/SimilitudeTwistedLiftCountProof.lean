import Langlands.BaseChange.Unitary.SimilitudeTwistedLiftCount
import Langlands.BaseChange.Unitary.SimilitudeTwistedClassCoordinates
import Langlands.BaseChange.Unitary.SimilitudeGramOrbitNorm
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryGramObstruction

/-! # The obstruction and count of rational lifts in a twisted fibre -/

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
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

def HasTwistedObstruction {X : Type} [Group X] (Γ : Subgroup X)
    (θ : X →* X) (p : X → Prop)
    {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
    [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}
    (a : SimilitudeNormCohomologyMaps k K P M n l)
    (R : X → SimilitudeAdelicNormCohomology k K P → Prop) : Prop :=
    ∃ (q : SimilitudeClassNormCoordinates a Γ θ p)
      (o : Quotient (similitudeTwistedClassSetoid ⊤ θ p) → a.upperCocentre.ker),
      (∀ y (hy : p y), R y (q.adelic (Quotient.mk _ ⟨y, hy⟩))) ∧
      (∀ c, (o c).val = normObstructionQuotient k K P (q.adelic c)) ∧
      ∀ y (hy : p y), Nonempty (SimilitudeRationalLifts Γ θ y ≃
        Fin (if o (Quotient.mk _ ⟨y, hy⟩) = 1 then Nat.card a.localization.ker else 0))

private theorem upperCount_of_obstruction {X : Type} [Group X] (Γ : Subgroup X)
    (θ : X →* X) (p : X → Prop)
    {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
    [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}
    (a : SimilitudeNormCohomologyMaps k K P M n l)
    (R : X → SimilitudeAdelicNormCohomology k K P → Prop)
    (h : HasTwistedObstruction Γ θ p a R) :
    ∃ o : Quotient (similitudeTwistedClassSetoid ⊤ θ p) → a.upperCocentre.ker,
      ∀ y (hy : p y), Nonempty (SimilitudeRationalLifts Γ θ y ≃
        Fin (if o (Quotient.mk _ ⟨y, hy⟩) = 1 then Nat.card a.localization.ker else 0)) := by
  obtain ⟨_, o, _, _, ho⟩ := h
  exact ⟨o, ho⟩

private theorem obstruction_of_coordinates {X : Type} [Group X] (Γ : Subgroup X)
    (θ : X →* X) (p : X → Prop)
    {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
    [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}
    (a : SimilitudeNormCohomologyMaps k K P M n l)
    (R : X → SimilitudeAdelicNormCohomology k K P → Prop)
    (h : ∃ q : SimilitudeClassNormCoordinates a Γ θ p,
      ∀ y (hy : p y), R y (q.adelic (Quotient.mk _ ⟨y, hy⟩)))
    (hm : ∀ y c, R y c → normObstructionQuotient k K P c ∈ a.upperCocentre.ker)
    (hs : ∀ y z, p y → IsTwistedConjugate ⊤ θ y z → p z) :
    HasTwistedObstruction Γ θ p a R := by
  obtain ⟨q, hq⟩ := h
  let Z := Quotient (similitudeTwistedClassSetoid ⊤ θ p)
  let b (c : Z) := normObstructionQuotient k K P (q.adelic c)
  have hb (c : Z) : b c ∈ a.upperCocentre.ker := by
    exact Quotient.inductionOn c fun y => hm _ _ (hq y.val y.property)
  let o (c : Z) : a.upperCocentre.ker := ⟨b c, hb c⟩
  refine ⟨q, o, hq, fun _ => rfl, ?_⟩
  intro y hy
  have ho (c : Z) : o c = 1 ↔ b c = 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  simp only [ho]
  exact q.rationalLifts_count y hy (fun {z} => hs y z hy)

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

omit [Algebra.IsQuadraticExtension K P] in
private theorem obstruction_orbitNorm (a : SimilitudeNormCohomologyMaps k K P M n l)
    {y : Y} (w : TwistedGramWitness (R := A) (K := K) C.centralizer D.generator l
      (E[A] y.val)) :
    π (ea (QuotientGroup.mk (fixedOrbitNorm k K L A w.parameter))) = 1 := by
  obtain ⟨z, hz⟩ := exists_tensorNorm_eq_of_ordinaryGram D C w.conjugator w.parameter w.gram_eq.symm
  refine normObstructionQuotient_eq_one_of_tensorNorm a _ (fixedOrbitNorm k M L A z) ?_
  rw [tensorNorm_fixedOrbitNorm D.cyclic, tensorNorm_fixedOrbitNorm D.cyclic, hz]

omit [Algebra.IsQuadraticExtension K P] in
/-- A twisted Gram coordinate has obstruction in the upper cocentre kernel. -/
theorem upperCocentre_twistedGram (a : SimilitudeNormCohomologyMaps k K P M n l)
    (r : Ref) (ha : ResolutionDescent k K P L A D.generator l)
    {y : Y} {c : SimilitudeAdelicNormCohomology k K P}
    (hy : IsTwistedGramCoordinate (r.map ι) (E[A] y.val) ((ea).symm c)) :
    π c ∈ a.upperCocentre.ker := by
  obtain ⟨w, u, hu, hc⟩ := hy
  have he := fixedOrbitNorm_coordinate (d₀ := r.parameter) (d := w.parameter) D.cyclic ha hu
  have ht := congrArg (ea) he
  rw [_root_.map_pow, hc, MulEquiv.apply_symm_apply, map_div, normQuotientMap_rational_adelic k K P a] at ht
  have hq (q : SimilitudeRationalNormCohomology k K P) : π (a.localization q) = 1 :=
    (mem_localization_range_iff k K P a _).mp ⟨q, rfl⟩
  rw [MonoidHom.mem_ker, a.upperCocentre_eq, ← _root_.map_pow, ← _root_.map_pow, ht, map_div,
    obstruction_orbitNorm D C a (y := y) w, hq, div_one, _root_.map_one]

set_option maxHeartbeats 3200000 in
/-- Compute the count while retaining the coordinate description of the
obstruction for comparisons of different adelic points. -/
theorem exists_twistedObstruction (a : SimilitudeNormCohomologyMaps k K P M n l)
    (r : Ref) (hk : ResolutionDescent k K P L k D.generator l)
    (ha : ResolutionDescent k K P L A D.generator l) :
    HasTwistedObstruction Γ θ p[g] a
      (fun y c => IsTwistedGramCoordinate (r.map ι) (E[A] y.val) ((ea).symm c)) :=
  obstruction_of_coordinates Γ θ p[g] a
    (fun y c => IsTwistedGramCoordinate (r.map ι) (E[A] y.val) ((ea).symm c))
    (exists_twistedClassNormCoordinates D C r a hk ha)
    (fun y c => upperCocentre_twistedGram D C a r ha (y := y) (c := c))
    (fun y z => isSimilitudeAdelicNormClass_of_twistedConjugate j τ l
      (similitudeTwist_period D) g (y := y) (z := z))

set_option maxHeartbeats 4500000 in
/-- The upper count also holds if the adelic fibre is empty. -/
theorem similitudeTwistedLiftCount (a : SimilitudeNormCohomologyMaps k K P M n l) :
    SimilitudeTwistedLiftCount D C a := by
  unfold SimilitudeTwistedLiftCount
  dsimp only [SimilitudeTwistedAdelicClasses]
  by_cases h : ∃ y : Y, p[g] y
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hk, ha, ⟨r⟩⟩ := exists_twistedGramReference D C (y := y) hy
    exact upperCount_of_obstruction Γ θ p[g] a _ (exists_twistedObstruction D C a r hk ha)
  · exact ⟨fun _ => 1, fun y hy => (h ⟨y, hy⟩).elim⟩

end Langlands.BaseChange.Unitary
