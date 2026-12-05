import Langlands.BaseChange.TwistedCharacter.CharacterTwistHead
import Langlands.BaseChange.TwistedCharacter.StandardTraceSpan
import Langlands.Representation.Induction.NormalizedProductCharacterTwist
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Representation.Classification.CuspidalProductContragredient

/-! # Langlands data stable under a unitary determinant twist

Let `χ` be a smooth unitary character of `E^×` and `χ_m = χ ∘ det` on `GL_m(E)`. This module
proves that an irreducible admissible representation `π` of `GL_n(E)` with `χ_n ⊗ π ≅ π` has
tempered Langlands data whose blocks `π_i` satisfy `χ_{n_i} ⊗ π_i ≅ π_i` and reduces membership
of its twisted traces in a subspace to membership of chosen twisted traces of the corresponding
standard modules. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory Classification GeneralLinear HarmonicAnalysis MeasureTheory
open PadicField.TopologicalData

universe v z

section Padic

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  (χ : letI := T.topology; Induction.SmoothCharacter ℂ E.Carrierˣ)

/-- The character `χ ∘ det` of `GL_m(E)`. -/
def smoothDeterminantCharacter (m : ℕ) : GeneralLinear m E.Carrier →* ℂˣ :=
  letI := T.topology
  χ.toMonoidHom.comp determinant

theorem isOpen_ker_smoothDeterminantCharacter (m : ℕ) :
    letI := T.topology
    IsOpen ((smoothDeterminantCharacter T χ m).ker : Set (GeneralLinear m E.Carrier)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup m
  exact χ.isOpen_ker.preimage (T.generalLinearDeterminant m).continuous

variable (hχu : letI := T.topology; ∀ x : E.Carrierˣ, ‖(χ.toMonoidHom x : ℂ)‖ = 1)

/-- Twist every tempered block by `χ ∘ det`, keeping the shape and the exponents. -/
def determinantTwistLanglandsDatum {n : ℕ} (d : T.TemperedLanglandsDatum.{z} n) :
    T.TemperedLanglandsDatum.{z} n := by
  let := T.topology
  exact
    { shape := d.shape
      blocks := fun i => (d.blocks i).twist (smoothDeterminantCharacter T χ (d.shape.size i))
        (isOpen_ker_smoothDeterminantCharacter T χ _)
      irreducible := fun i => (isIrreducible_twist_iff _ _).mpr (d.irreducible i)
      tempered := fun i => by
        let := T.generalLinearTopologicalGroup (d.shape.size i)
        let := T.centralQuotientMeasurableSpace (d.shape.size i)
        intro ν _
        exact isTemperedModCenter_unitaryTwist _ (isOpen_ker_smoothDeterminantCharacter T χ _)
          (fun g => hχu _) ν (d.tempered i ν)
      exponent := d.exponent
      strictAnti := d.strictAnti }

private def productDeterminantTwistBundledEquiv {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ τ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E.Carrier) (V i))
    (hρ : letI := T.topology; ∀ i, IsSmooth (ρ i))
    (hτ : letI := T.topology; ∀ i, IsSmooth (τ i))
    (e : Representation.Equiv (T.normalizedProductInduced B ρ)
      (twist (smoothDeterminantCharacter T χ n) (T.normalizedProductInduced B τ))) :
    letI := T.topology
    Representation.Equiv
      (((T.normalizedProductInductionFunctor B).obj
        (fun i => SmoothRep.of (ρ i) (hρ i))).representation)
      (twist (smoothDeterminantCharacter T χ n)
        ((T.normalizedProductInductionFunctor B).obj
          (fun i => SmoothRep.of (τ i) (hτ i))).representation) := e

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The standard module of the twisted datum is the twist of the standard module. -/
def determinantTwistStandardModuleEquiv {n : ℕ} (d : T.TemperedLanglandsDatum.{z} n) :
    letI := T.topology
    (determinantTwistLanglandsDatum T χ hχu d).standardModule.representation.Equiv
      (twist (smoothDeterminantCharacter T χ n) d.standardModule.representation) := by
  let := T.topology
  let d' := determinantTwistLanglandsDatum T χ hχu d
  let ψ (i : Fin d.shape.length) := smoothDeterminantCharacter T χ (d.shape.size i)
  let c (i : Fin d.shape.length) := T.determinantPowerCharacter (d.shape.size i) (d.exponent i)
  let π (i : Fin d.shape.length) := twist (c i) (d.blocks i).representation
  let π' (i : Fin d.shape.length) := twist (c i) (twist (ψ i) (d.blocks i).representation)
  have h (i : Fin d.shape.length) : π' i = twist (χ.toMonoidHom.comp determinant) (π i) := by
    change twist (c i) (twist (ψ i) (d.blocks i).representation) =
      twist (ψ i) (twist (c i) (d.blocks i).representation)
    rw [twist_twist, twist_twist]
    congr 1
    ext g
    simp only [MonoidHom.mul_apply, Units.val_mul]
    exact mul_comm _ _
  let S (ξ : ∀ i, Representation ℂ (GeneralLinear (d.shape.size i) E.Carrier) (d.blocks i)) :=
    Representation.Equiv (T.normalizedProductInduced d.shape ξ)
      (twist (smoothDeterminantCharacter T χ n) (T.normalizedProductInduced d.shape π))
  have eraw : S π' := Eq.mpr (congrArg S (funext h))
    (T.normalizedProductDeterminantTwistEquiv d.shape χ π).symm
  have hπ (i : Fin d.shape.length) : IsSmooth (π i) :=
    (T.twistedBlocks d.shape d.blocks d.exponent i).isSmooth
  have hπ' (i : Fin d.shape.length) : IsSmooth (π' i) :=
    (T.twistedBlocks d'.shape d'.blocks d'.exponent i).isSmooth
  let e := productDeterminantTwistBundledEquiv T χ d.shape π' π hπ' hπ eraw
  have hsource : (T.normalizedProductInductionFunctor d.shape).obj
      (fun i => SmoothRep.of (π' i) (hπ' i)) = d'.standardModule := by
    apply congrArg (T.normalizedProductInductionFunctor d.shape).obj
    rfl
  have htarget : (T.normalizedProductInductionFunctor d.shape).obj
      (fun i => SmoothRep.of (π i) (hπ i)) = d.standardModule := by
    apply congrArg (T.normalizedProductInductionFunctor d.shape).obj
    rfl
  let comparison (A B : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier)) :=
    Representation.Equiv A.representation
      (twist (smoothDeterminantCharacter T χ n) B.representation)
  exact Eq.mp (congrArg₂ comparison hsource htarget) e

include hχu in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- An irreducible admissible representation `π` with `χ_n ⊗ π ≅ π` has ordered tempered
Langlands data whose blocks satisfy `χ_{n_i} ⊗ π_i ≅ π_i`. -/
theorem exists_determinantStable_temperedLanglandsHead {n : ℕ} (hn : 0 < n)
    (π : letI := T.topology; SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
    (hπ : letI := T.topology; π.representation.IsIrreducible)
    (hAdm : letI := T.topology; π.IsAdmissible)
    (A : letI := T.topology
      (twist (smoothDeterminantCharacter T χ n) π.representation).Equiv π.representation) :
    letI := T.topology
    ∃ d : T.TemperedLanglandsDatum.{max v z} n, d.IsLanglandsHead π ∧
      ∀ i, Nonempty ((twist (smoothDeterminantCharacter T χ (d.shape.size i))
        (d.blocks i).representation).Equiv (d.blocks i).representation) := by
  let := T.topology
  obtain ⟨d, hd⟩ := glRegularLanglandsExhaustion.{v,z} p E T n hn π hπ hAdm
  refine ⟨d, hd, ?_⟩
  let d' := determinantTwistLanglandsDatum T χ hχu d
  let π' := π.twist (smoothDeterminantCharacter T χ n) (isOpen_ker_smoothDeterminantCharacter T χ n)
  have hd' : d'.IsLanglandsHead π' :=
    ((isIrreducibleHead_twist_iff (smoothDeterminantCharacter T χ n)
      d.standardModule.representation π.representation).mpr hd).of_equiv
      (determinantTwistStandardModuleEquiv T χ hχu d).symm
  let e : π ≅ π' := SmoothRep.mkIso A.symm
  obtain ⟨a, ha, hb⟩ := glRegularLanglandsDataUniqueness.{v,z} p E T n hn d d' π π'
    hd.isLanglandsQuotient hd'.isLanglandsQuotient ⟨e⟩
  change Fin d.shape.length ≃o Fin d.shape.length at a
  have he : a = OrderIso.refl _ := Subsingleton.elim _ _
  subst a
  intro i
  obtain ⟨eᵢ⟩ := (hb i).2
  exact ⟨(SmoothRep.equivOfIso eᵢ).symm⟩

include hχu in
set_option maxHeartbeats 800000 in
/-- Suppose that for each tempered Langlands datum with stable blocks there is a standard
module twisting isomorphism whose trace lies in a given subspace. Then the subspace contains
the twisted trace of every irreducible admissible representation with any twisting
isomorphism. -/
theorem determinantStableLanglandsTraceSpan {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [IsFiniteMeasureOnCompacts μ]
      [μ.IsMulLeftInvariant] (L : Submodule ℂ (Distribution (GeneralLinear n E.Carrier))),
      (∀ (t : T.TemperedLanglandsDatum.{max v z} n)
        (_ : ∀ i, (twist (smoothDeterminantCharacter T χ (t.shape.size i))
          (t.blocks i).representation).Equiv (t.blocks i).representation),
        ∃ Astd : (twist (smoothDeterminantCharacter T χ n) t.standardModule.representation).Equiv
            t.standardModule.representation,
          twistedDistribution μ t.standardModule.representation (temperedStandard_isAdmissible T t)
            Astd.toLinearMap ∈ L) →
      ∀ (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
        (hπ : π.IsAdmissible), π.IsIrreducible →
        ∀ A : (twist (smoothDeterminantCharacter T χ n) π.representation).Equiv π.representation,
          twistedDistribution μ π.representation hπ A.toLinearMap ∈ L := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ _ _ _ μ _ _ L hStandard
  have hAll (a : T.Multisegment.{max v z, v}) :
      ∀ (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
        (hπ : π.IsAdmissible), a.IsLanglandsHead π →
        ∀ A : (twist (smoothDeterminantCharacter T χ n) π.representation).Equiv
            π.representation,
          twistedDistribution μ π.representation hπ A.toLinearMap ∈ L := by
    induction a using (Multisegment.wellFounded_rankLT (T := T)).induction with
    | h a ih =>
      intro π hπ ha A
      have hπirr := Aubert.LanglandsHeadDuality.isIrreducible_of_isLanglandsHead E T ha
      obtain ⟨t, ht, hStable⟩ :=
        exists_determinantStable_temperedLanglandsHead T χ hχu hn π hπirr hπ A
      obtain ⟨a', ha', hFin, hOrder⟩ := temperedLanglandsHeadOrder.{v,z} p E T n hn t π ht
      have haEq : a' = a :=
        (multisegmentHeadClassification E T n a' a π π ha' ha).mpr ⟨Iso.refl π⟩
      subst a'
      obtain ⟨Astd, hAstd⟩ := hStandard t fun i => Classical.choice (hStable i)
      refine twistedDistribution_mem_of_irreducibleHead_characterTwist μ
        (smoothDeterminantCharacter T χ n) L t.standardModule (temperedStandard_isAdmissible T t)
        hFin Astd hAstd π hπ ht A ?_
      intro D hD hDirr hSub AD
      obtain ⟨b, _, hb⟩ := multisegmentHeadExhaustion.{v,z} E T n D hDirr
      exact ih b (hOrder b D hb hSub) D hD hb AD
  intro π hπ hπirr A
  obtain ⟨a, _, ha⟩ := multisegmentHeadExhaustion.{v,z} E T n π hπirr
  exact hAll a π hπ ha A

end Padic

end Langlands.BaseChange
