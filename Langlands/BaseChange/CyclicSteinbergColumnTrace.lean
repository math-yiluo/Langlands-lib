import Langlands.BaseChange.CyclicSteinbergColumnTestAction
import Langlands.BaseChange.CyclicSteinbergGlobalRowTwist
import Langlands.BaseChange.CyclicSteinbergReversalImage
import Langlands.BaseChange.CyclicCenteredSteinberg
import Langlands.Representation.Families.InducedTwistExclusionAlgebra

/-! # The twisted trace on the induced Steinberg representation -/

noncomputable section

namespace Langlands.BaseChange.CyclicSteinbergColumnTrace

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands Hecke
open CyclicCenteredSteinberg CyclicSteinbergReversalImage CyclicPrincipalSeriesRowFactorization
open CyclicSteinbergGlobalRowTwist CyclicSteinbergColumnFixedRowTwist
open CyclicSteinbergColumnTestAction CyclicPrincipalSeriesDetTwist CyclicSteinbergRectangularParameters
open Conductor.UnramifiedPrincipalSeries (principalSeries IsResidueCardinality residueCardinality_pos)

universe u v

section Restriction

variable {H : Type*} [Group H] {X V : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ H V} {σ : Representation ℂ H X} {η : H →* ℂˣ}

private def restriction (S : Subrepresentation ρ) (A : (twist η ρ).IntertwiningMap ρ)
    (hA : Set.MapsTo A S.toSubmodule S.toSubmodule) :
    (twist η S.toRepresentation).IntertwiningMap S.toRepresentation where
  toLinearMap := (A.toLinearMap.comp S.toSubmodule.subtype).codRestrict _ (fun x => hA x.property)
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Representation.IntertwiningMap.isIntertwining _ _ A g x.val

private theorem exists_transported_twist (S : Subrepresentation ρ)
    (A : (twist η ρ).IntertwiningMap ρ) (hA : Set.MapsTo A S.toSubmodule S.toSubmodule)
    (hnz : ∃ v ∈ S.toSubmodule, A v ≠ 0) (E : S.toRepresentation.Equiv σ) (K : Subgroup H)
    (hfix : ∀ v ∈ S.toSubmodule, v ∈ fixedVectors ρ K → A v = v) :
    ∃ B : (twist η σ).IntertwiningMap σ, B ≠ 0 ∧ ∀ x ∈ fixedVectors σ K, B x = x := by
  let C := restriction S A hA
  let B := E.toIntertwiningMap.comp (C.comp (twistIntertwining η E.symm.toIntertwiningMap))
  refine ⟨B, ?_, ?_⟩
  · intro hzero
    obtain ⟨v, hv, hnv⟩ := hnz
    let y : S.toSubmodule := ⟨v, hv⟩
    have he := DFunLike.congr_fun hzero (E y)
    change E (C (E.symm (E y))) = 0 at he
    rw [E.symm_apply_apply, ← map_zero E] at he
    exact hnv (congrArg Subtype.val (E.injective he))
  · intro x hx
    let y := (fixedVectorsEquiv E.symm K ⟨x, hx⟩ : fixedVectors S.toRepresentation K)
    have hy : (y.val.val : V) ∈ fixedVectors ρ K :=
      fun g => congrArg Subtype.val (y.property g)
    have hC : C y.val = y.val := Subtype.ext (hfix _ y.val.property hy)
    change E (C y.val) = x
    rw [hC]
    exact E.apply_symm_apply x

end Restriction

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n

variable {m r d : ℕ} {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
  {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)

set_option hygiene false in
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "W" => Equiv.Perm (Fin (m + 1))

/-- The normalized product of the centered Steinberg twists in row order. -/
abbrev inducedSteinberg (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) :=
  (T).normalizedProductInduced (rowShape h)
    (fun i => twist ((T).determinantUnramifiedCharacter (d + 1) (ζ ^ i.val))
      (steinberg.{u, v} F d).representation)

private def castTwistEquiv {a b : ℕ} (h : a = b)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear a F.Carrier)) (ζ : ℂˣ) :
    let C := Derivative.generalLinearRankCast T h
    ((C.obj (J.twist ((T).determinantUnramifiedCharacter a ζ)
      ((T).isOpen_ker_determinantUnramifiedCharacter a ζ))).representation).Equiv
      (twist ((T).determinantUnramifiedCharacter b ζ) (C.obj J).representation) := by
  subst b
  exact Representation.Equiv.refl _

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_centered_image_equiv (h : m + 1 = r * (d + 1))
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    let z := rectangularParameters h q (centeredScale q d) (by exact_mod_cast residueCardinality_pos hq)
      (centeredScale_pos F hq d) ζ
    ∀ (S : (principalSeries hϖ m hq (z ∘ ((rectangularReversal h)⁻¹ : W))).IntertwiningMap
      (principalSeries hϖ m hq z)), S ≠ 0 →
        Nonempty (S.range.toRepresentation.Equiv (inducedSteinberg.{u, v} F h ζ)) := by
  intro z S hS
  obtain ⟨E⟩ := nonempty_image_equiv_twistedHeads F hϖ hq h (centeredScale q d)
    (centeredScale_pos F hq d) ζ hζ (centeredInitial.{u, v} F d) (centeredInitialParameter F d)
    (centeredInitialParameter_val F hq d) (centeredInitialLine F d) (centeredInitial_scalar F hϖ d)
    (centeredHead.{u, v} F d) (centeredHead_isSegmentHead F d) S hS
  let E' := (T).normalizedProductInducedEquiv (rowShape h)
    (fun i => castTwistEquiv F (Nat.mul_one (d + 1)) (centeredHead.{u, v} F d) (ζ ^ i.val))
  exact ⟨E.trans E'⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace G] [BorelSpace G]
  (hord : FML.ord F.Carrier (ϖ : F.Carrier) = 1)
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (hmass : μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
  (μG : Measure G) [μG.IsHaarMeasure]

/-- The actual ordered induction of Steinberg twists has a nonzero
self-intertwiner for the determinant twist whose trace equals its ordinary
character on column-parahoric tests. -/
def HasColumnTraceEquality (h : m + 1 = r * (d + 1)) (hr : 0 < r) (ζ : ℂˣ) : Prop :=
  let P := inducedSteinberg.{u, v} F h ζ
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  let K := (rotationParahoric hπ (columnShape h hr)).toSubgroup
  ∃ (hP : IsAdmissible P) (B : (twist η P).IntertwiningMap P), B ≠ 0 ∧
    (∀ x ∈ fixedVectors P K, B x = x) ∧
    ∀ φ : SchwartzBruhat G, φ ∈ TestFunction.biInvariant K K →
      twistedDistribution μG P hP B.toLinearMap φ = Character.distribution μG P hP φ

include hq hord hmass in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the normalized row map to the reversal image yields V.6 on the
actual normalized induction of the centered Steinberg twists. -/
theorem hasColumnTraceEquality (h : m + 1 = r * (d + 1)) (hr : 0 < r) (ζ : ℂˣ)
    (hζ : IsPrimitiveRoot (ζ : ℂ) r) : HasColumnTraceEquality.{u, v} F hπ hϖ μG h hr ζ := by
  let scale := centeredScale q d
  have hs : 0 < scale := centeredScale_pos F hq d
  let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  let K := (rotationParahoric hπ (columnShape h hr)).toSubgroup
  obtain ⟨S, A, hmodel, hfix⟩ := hasColumnFixedTwist hπ hϖ hq μG hord μ hmass h hr scale hs ζ hζ
  obtain ⟨hS, hAne, _⟩ := hmodel
  have hA := rectangular_reversal_mapsTo F hπ hϖ hq hord μ hmass h scale hs ζ hζ S hS A
  obtain ⟨E⟩ := nonempty_centered_image_equiv F hϖ hq h ζ hζ S hS
  have hV : IsAdmissible (principalSeries hϖ m hq z) :=
    (isAdmissible_iff_of_equiv (scalarPrincipalSeriesEquiv F hϖ hq z)).mpr
      (SphericalExistence.principalSeriesOfTuple_isAdmissible F z)
  have hP := isAdmissible_of_equiv E (InducedTwistExclusion.isAdmissible_subrepresentation hV S.range)
  obtain ⟨B, hB, hBfix⟩ := exists_transported_twist S.range A hA hAne E K hfix
  exact ⟨hP, B, hB, hBfix,
    fun φ hφ => twistedDistribution_eq_of_fixed μG _ hP B.toLinearMap hBfix φ hφ⟩

end Langlands.BaseChange.CyclicSteinbergColumnTrace

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified
open CyclicSteinbergColumnTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

/-- Waldspurger V.6 on the actual induction of the centered Steinberg twists. -/
def CyclicSteinbergColumnTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m d r : ℕ} {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
    (_hord : FML.ord F.Carrier (ϖ : F.Carrier) = 1) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (_hmass : μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    [MeasurableSpace (GeneralLinear (m + 1) F.Carrier)] [BorelSpace (GeneralLinear (m + 1) F.Carrier)]
    (μG : Measure (GeneralLinear (m + 1) F.Carrier)) [μG.IsHaarMeasure]
    (h : m + 1 = r * (d + 1)) (hr : 0 < r) (ζ : ℂˣ) (_hζ : IsPrimitiveRoot (ζ : ℂ) r),
    HasColumnTraceEquality.{u, v} F hπ hϖ μG h hr ζ

set_option backward.isDefEq.respectTransparency false in
theorem cyclicSteinbergColumnTrace : CyclicSteinbergColumnTraceStatement.{u, v} := by
  intro p hp F mF bF m d r π hπ ϖ hϖ q hq hord μ hμ hmass mG bG μG hμG h hr ζ hζ
  exact hasColumnTraceEquality F hπ hϖ hq hord μ hmass μG h hr ζ hζ

end Langlands.BaseChange
