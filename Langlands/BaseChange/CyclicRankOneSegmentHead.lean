import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Induction.HeadTailBinaryProduct
import Langlands.Representation.Unramified.SphericalBorelCoefficient

/-! # The unramified rank-one segment head in the scalar Borel model -/

noncomputable section

namespace Langlands.BaseChange.CyclicRankOneSegmentHead

open GeneralLinear Classification CategoryTheory ValuativeRel
open Conductor.UnramifiedPrincipalSeries
open Conductor.OrderedUnramifiedProductComparison (data_ord lineEquiv principalSeriesEquiv)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] Unramified.heckeFieldTopology Unramified.heckeFieldValuativeRel
  Unramified.heckeFieldLocalField Unramified.heckeGeneralLinearTopology
  Unramified.heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData
local notation "G" => GeneralLinear

/-- The uniformizer parameter of the `|·|^s` twist of an unramified character. -/
def shiftedParameter (z : ℂˣ) (s : ℝ) : ℂˣ :=
  realPowerCharacter (T).normalizedAbsUnits s (T).uniformizerUnit * z

variable {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q) {r : ℕ}

private theorem determinantPowerCharacter_eq (s : ℝ) (g : G 1 F.Carrier) :
    (T).determinantPowerCharacter 1 s g =
      character hϖ (realPowerCharacter (T).normalizedAbsUnits s (T).uniformizerUnit) (determinant g) := by
  have h := DFunLike.congr_fun ((T).realPowerDeterminant_eq_unramifiedCharacter 1 s) g
  change (T).determinantPowerCharacter 1 s g =
    realPowerCharacter (T).normalizedAbsUnits s (T).uniformizerUnit ^ (T).ord (determinant g) at h
  rw [h, character_apply]
  exact congrArg (fun j : ℤ =>
    (realPowerCharacter (T).normalizedAbsUnits s (T).uniformizerUnit) ^ j)
    (data_ord hϖ (determinant g))

private theorem shift_scalar (A : SmoothRep.{0, u, v} ℂ (G 1 F.Carrier)) (z : ℂˣ)
    (hA : ∀ g x, A.representation g x = (character hϖ z (determinant g) : ℂ) • x)
    (s : ℝ) (g : G 1 F.Carrier) (x : (T).segmentFactor A s) :
    ((T).segmentFactor A s).representation g x =
      (character hϖ (shiftedParameter F z s) (determinant g) : ℂ) • x := by
  change ((T).determinantPowerCharacter 1 s g : ℂ) • A.representation g x = _
  rw [hA, smul_smul, determinantPowerCharacter_eq F hϖ s g]
  simp only [shiftedParameter, character_apply, mul_zpow, Units.val_mul]

/-- Product of rank-one blocks with a real power at each position. -/
abbrev powerProduct (A : SmoothRep.{0, u, v} ℂ (G 1 F.Carrier)) (s : Fin (r + 1) → ℝ) :=
  ((T).normalizedProductInductionFunctor (BlockShape.uniform (r + 1) 1 Nat.one_pos)).obj
    (fun i => (T).segmentFactor A (s i))

set_option backward.isDefEq.respectTransparency false in
/-- On singleton blocks the real-power product is the scalar principal series with the
shifted diagonal parameters. -/
def powerProductEquiv (A : SmoothRep.{0, u, v} ℂ (G 1 F.Carrier)) (z : ℂˣ)
    (e : A ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.representation g x = (character hϖ z (determinant g) : ℂ) • x)
    (s : Fin (r + 1) → ℝ) :
    (principalSeries hϖ r hq (shiftedParameter F z ∘ s)).Equiv
      ((Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))).obj
        (powerProduct F A s)).representation := by
  let X (i : Fin (r + 1)) := (T).segmentFactor A (s i)
  let hb := Nat.mul_one (r + 1)
  let E := principalSeriesEquiv hϖ r hq (shiftedParameter F z ∘ s) X
    (lineEquiv fun _ => e) (fun i => shift_scalar F hϖ A z hA (s i))
  have H := (T).normalizedProductInductionRankTransportIso hb
    (BlockShape.uniform (r + 1) 1 Nat.one_pos) X
  refine E.trans (SmoothRep.equivOfIso ?_)
  exact H.symm

/-- The segment whose initial cuspidal class is represented by `A`. -/
abbrev segment (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (r : ℕ) :
    (T).Segment.{max u v, u} := ⟨⟨1, Nat.one_pos, A.isoClass⟩, r + 1, Nat.succ_pos r⟩

/-- The source parameters of the rank-one segment head quotient. -/
def ascendingTuple (z : ℂˣ) (r : ℕ) : Fin (r + 1) → ℂˣ :=
  fun i => shiftedParameter F z (i.val : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar Borel presentation of the increasing segment induction. -/
def increasingSegmentEquiv (A : SmoothRep.{0, u, v} ℂ (G 1 F.Carrier)) (z : ℂˣ)
    (e : A ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.representation g x = (character hϖ z (determinant g) : ℂ) • x) :
    (principalSeries hϖ r hq (ascendingTuple F z r)).Equiv
      ((Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))).obj
        ((T).segmentInduced A (r + 1) Nat.one_pos)).representation :=
  powerProductEquiv F hϖ hq A z e hA (fun i : Fin (r + 1) => i.val)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar Borel presentation of the decreasing segment induction. -/
def decreasingSegmentEquiv (A : SmoothRep.{0, u, v} ℂ (G 1 F.Carrier)) (z : ℂˣ)
    (e : A ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.representation g x = (character hϖ z (determinant g) : ℂ) • x) :
    (principalSeries hϖ r hq (ascendingTuple F z r ∘ Fin.rev)).Equiv
      ((Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))).obj
        ((T).segmentInducedDown A (r + 1) Nat.one_pos)).representation := by
  let down (i : Fin (r + 1)) : ℝ := ((r + 1) - 1 - i.val : ℕ)
  have hpos (i : Fin (r + 1)) : (Fin.rev i).val = (r + 1) - 1 - i.val := by
    simp only [Fin.val_rev]
    omega
  have hdown : shiftedParameter F z ∘ down = ascendingTuple F z r ∘ Fin.rev := by
    funext i
    simp only [Function.comp_apply, ascendingTuple, hpos, down]
  rw [← hdown]
  exact powerProductEquiv F hϖ hq A z e hA down

private theorem cast_exists_surjection {a b : ℕ} (h : a = b)
    (A B : SmoothRep.{0, u, max u v} ℂ (G a F.Carrier))
    (f : A.representation.IntertwiningMap B.representation) (hf : Function.Surjective f) :
    let C := Derivative.generalLinearRankCast T h
    ∃ f' : (C.obj A).representation.IntertwiningMap (C.obj B).representation,
      Function.Surjective f' := by
  subst b
  exact ⟨f, hf⟩

private theorem cast_exists_injection {a b : ℕ} (h : a = b)
    (A B : SmoothRep.{0, u, max u v} ℂ (G a F.Carrier))
    (f : A.representation.IntertwiningMap B.representation) (hf : Function.Injective f) :
    let C := Derivative.generalLinearRankCast T h
    ∃ f' : (C.obj A).representation.IntertwiningMap (C.obj B).representation,
      Function.Injective f' := by
  subst b
  exact ⟨f, hf⟩

set_option backward.isDefEq.respectTransparency false in
private theorem transported_head_quotient
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (r : ℕ)
    (J : SmoothRep.{0, u, max u v} ℂ (G ((r + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A r) J) :
    let C := Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))
    let U := (T).segmentInduced A.obj (r + 1) Nat.one_pos
    ∃ f : (C.obj U).representation.IntertwiningMap (C.obj J).representation,
      Function.Surjective f := by
  let Δ := segment F A r
  have hAΔ : Δ.base.IsRepresentedBy A := rfl
  obtain ⟨_, f, hf, _⟩ := ((T).isSegmentHead_iff Δ J A hAΔ).mp hJ
  exact cast_exists_surjection F _ _ _ f hf

set_option backward.isDefEq.respectTransparency false in
private theorem transported_head_embedding
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (r : ℕ)
    (J : SmoothRep.{0, u, max u v} ℂ (G ((r + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A r) J) :
    let C := Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))
    let D := (T).segmentInducedDown A.obj (r + 1) Nat.one_pos
    ∃ j : (C.obj J).representation.IntertwiningMap (C.obj D).representation,
      Function.Injective j := by
  let Δ := segment F A r
  have hAΔ : Δ.base.IsRepresentedBy A := rfl
  obtain ⟨_, j, hj, _⟩ := hJ.isIrreducibleSocle_down A hAΔ
  exact cast_exists_injection F _ _ _ j hj

section Factorization

variable {H : Type*} [Group H] {X P Y U D : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup D] [Module ℂ D]

/-- The middle representation is a quotient of the source and a subrepresentation
of the target. -/
def HasSurjectionEmbedding (ρ : Representation ℂ H X) (π : Representation ℂ H P)
    (σ : Representation ℂ H Y) : Prop :=
  ∃ (f : ρ.IntertwiningMap π) (j : π.IntertwiningMap σ),
    Function.Surjective f ∧ Function.Injective j

private theorem hasSurjectionEmbedding_of_equivs
    {ρ : Representation ℂ H X} {π : Representation ℂ H P} {σ : Representation ℂ H Y}
    {up : Representation ℂ H U} {down : Representation ℂ H D}
    (Eup : ρ.Equiv up) (Edown : σ.Equiv down)
    (hq : ∃ f : up.IntertwiningMap π, Function.Surjective f)
    (hj : ∃ j : π.IntertwiningMap down, Function.Injective j) :
    HasSurjectionEmbedding ρ π σ := by
  obtain ⟨f, hf⟩ := hq
  obtain ⟨j, hj⟩ := hj
  exact ⟨f.comp Eup.toIntertwiningMap, Edown.symm.toIntertwiningMap.comp j,
    hf.comp Eup.surjective, Edown.symm.injective.comp hj⟩

end Factorization

set_option backward.isDefEq.respectTransparency false in
/-- The head of an unramified rank-one segment is a quotient of the scalar principal
series of the increasing exponents and embeds into that of the decreasing exponents. -/
theorem exists_segment_head_maps
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (z : ℂˣ)
    (e : A.obj ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.obj.representation g x = (character hϖ z (determinant g) : ℂ) • x)
    (J : SmoothRep.{0, u, max u v} ℂ (G ((r + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A r) J) :
    let X := principalSeries hϖ r hq (ascendingTuple F z r)
    let Y := principalSeries hϖ r hq (ascendingTuple F z r ∘ Fin.rev)
    let J' := (Derivative.generalLinearRankCast T (Nat.mul_one (r + 1))).obj J
    HasSurjectionEmbedding X J'.representation Y :=
  hasSurjectionEmbedding_of_equivs
    (increasingSegmentEquiv F hϖ hq (r := r) A.obj z e hA)
    (decreasingSegmentEquiv F hϖ hq (r := r) A.obj z e hA)
    (transported_head_quotient F A r J hJ) (transported_head_embedding F A r J hJ)

end Langlands.BaseChange.CyclicRankOneSegmentHead

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel CyclicRankOneSegmentHead
open Conductor.UnramifiedPrincipalSeries

attribute [local instance] Unramified.heckeFieldTopology Unramified.heckeFieldValuativeRel
  Unramified.heckeFieldLocalField Unramified.heckeGeneralLinearTopology
  Unramified.heckeGeneralLinearTopologicalGroup

universe u v

/-- Every unramified rank-one segment head is both a quotient of the increasing
scalar Borel principal series and a subrepresentation of the reversed series. -/
def CyclicRankOneSegmentHeadStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (z : ℂˣ)
    (_e : A.obj ≃ₗ[ℂ] ℂ)
    (_hA : ∀ g x, A.obj.representation g x = (character hϖ z (determinant g) : ℂ) • x)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((r + 1) * 1) F.Carrier))
    (_hJ : F.canonicalTopologicalData.IsSegmentHead (segment F A r) J),
    let X := principalSeries hϖ r hq (ascendingTuple F z r)
    let Y := principalSeries hϖ r hq (ascendingTuple F z r ∘ Fin.rev)
    let J' := (Derivative.generalLinearRankCast F.canonicalTopologicalData (Nat.mul_one (r + 1))).obj J
    HasSurjectionEmbedding X J'.representation Y

theorem cyclicRankOneSegmentHead : CyclicRankOneSegmentHeadStatement.{u, v} := by
  intro p hp F r ϖ hϖ q hq A z e hA J hJ
  exact exists_segment_head_maps F hϖ hq A z e hA J hJ

end Langlands.BaseChange
