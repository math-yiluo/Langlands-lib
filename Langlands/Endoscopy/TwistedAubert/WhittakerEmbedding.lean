import Langlands.Endoscopy.Classification.LocalAubertStandard
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Representation.Whittaker.MirabolicFunctionalTransfer
import Langlands.Representation.Whittaker.SupercuspidalKirillovProof
import Langlands.Representation.RankinSelberg.SupercuspidalProductGamma
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof

/-! # Whittaker compatibility of an ordinary embedding in the column induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear HarmonicAnalysis Whittaker RankinSelberg

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}

private theorem productLine (ψ : letI := E.canonicalTopologicalData.topology;
    UnitaryAdditiveCharacter E.Carrier) {t : ℕ} (B : BlockShape (t+1)) :
    letI := E.canonicalTopologicalData.topology
    ∀ A : ∀ i, SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := B.size i),
    IsOfWhittakerType t (standardCharacter ψ t)
      (E.canonicalTopologicalData.normalizedProductInduced B
        (fun i => (A i).obj.representation)) := by
  let := E.canonicalTopologicalData.topology
  rcases B with ⟨k,size,pos,total⟩
  obtain ⟨m,rfl⟩ : ∃ m : Fin k → ℕ, size = fun i => m i + 1 :=
    ⟨fun i => size i - 1,funext fun i => (Nat.sub_add_cancel (pos i)).symm⟩
  intro A
  refine normalizedProductWhittakerType p E ψ t k m total
    (fun i => (A i).obj.representation) ?_
  intro i
  exact isOfWhittakerType_of_supercuspidalKirillov supercuspidalKirillov
    (A i).property.2 (A i).property.1

private theorem changeCharacter (ψ : letI := E.canonicalTopologicalData.topology;
    UnitaryAdditiveCharacter E.Carrier) {t : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (t+1) E.Carrier) W) :
    letI := E.canonicalTopologicalData.topology
    IsOfWhittakerType t (standardCharacter ψ t) π →
    Nonempty (functionals (upperUnipotent (t+1) E.Carrier) (entrywiseCharacter ψ.complex (t+1))
      π ≃ₗ[ℂ] ℂ) := by
  let := E.canonicalTopologicalData.topology
  rw [entrywiseCharacter_eq_standardCharacter ψ t]
  exact fun h => h.2.2

variable {n : ℕ} {X Y : GLComplex.{u,v} E.canonicalTopologicalData n}

set_option maxHeartbeats 900000 in
theorem Columns.whittakerLine (L : Y.Columns) (hn : 0 < n)
    (ψ : letI := E.canonicalTopologicalData.topology; UnitaryAdditiveCharacter E.Carrier) : letI := E.canonicalTopologicalData.topology
    Nonempty (functionals (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n)
      (action E.canonicalTopologicalData Y.A) ≃ₗ[ℂ] ℂ) := by
  let := E.canonicalTopologicalData.topology
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨l⟩ := changeCharacter ψ _ (productLine ψ L.shape L.A)
  exact ⟨(functionalsCongr L.equiv).trans l⟩

variable {D : E.TopologicalData} {U V : GLComplex.{u,v} D n}

/-- Preservation of a nonzero functional for the specified character. -/
def FixesFunctional (U : GLComplex.{u,v} D n) (N : Subgroup (GeneralLinear n E.Carrier))
    (χ : N →* ℂˣ) : Prop :=
  ∃ Ω : functionals N χ (action D U.A), Ω ≠ 0 ∧ ∀ x, Ω.val (U.T x) = Ω.val x

set_option maxHeartbeats 800000 in
theorem commute_of_functionals {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ}
    (hN : letI := D.topology; Jacquet.Localization.IsLimitOfCompactSubgroups N)
    (hU : U.FixesFunctional N χ) (hV : V.FixesFunctional N χ)
    (line : Nonempty (functionals N χ (action D V.A) ≃ₗ[ℂ] ℂ))
    (hirr : (action D U.A).IsIrreducible) (ht : U.θ = V.θ)
    (i : (action D U.A).IntertwiningMap (action D V.A)) (hi : Function.Injective i) :
    ∀ x, i (U.T x) = V.T (i x) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  obtain ⟨ℓ,hℓ,hx⟩ := hU
  obtain ⟨Ω,hΩ,hy⟩ := hV
  obtain ⟨e⟩ := line
  have span (L : functionals N χ (action D V.A)) : ∃ c : ℂ, L = c • Ω := by
    refine ⟨e L / e Ω, e.injective ?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (e.map_ne_zero_iff.mpr hΩ)]
  have hχ := character_isLocallyConstant_of_hasFunctional N χ (action D U.A) U.A.property
    ⟨ℓ, fun h => hℓ (Subtype.ext h)⟩
  have extend (f : (action D U.A).IntertwiningMap (action D V.A)) (hf : Function.Injective f) :
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x, c * Ω.val (f x) = ℓ.val x := by
    obtain ⟨L,hL⟩ := functionalsComap_surjective_of_smooth N hN χ hχ f hf V.A.property ℓ
    obtain ⟨c,rfl⟩ := span L
    refine ⟨c,?_,fun x => congrArg (fun t : functionals N χ (action D U.A) => t.val x) hL⟩
    rintro rfl
    rw [zero_smul,map_zero] at hL
    exact hℓ hL.symm
  obtain ⟨c,hc,hiℓ⟩ := extend i hi
  have hci (x) : Ω.val (i (U.T x)) = Ω.val (i x) := by
    apply mul_left_cancel₀ hc
    rw [hiℓ,hiℓ,hx]
  let j : (action D U.A).IntertwiningMap (action D V.A) :=
    ⟨V.T.symm.toLinearMap.comp (i.toLinearMap.comp U.T.toLinearMap),fun g => by
      ext x
      change V.T.symm (i (U.T (action D U.A g x))) =
        action D V.A g (V.T.symm (i (U.T x)))
      apply V.T.injective
      rw [V.T.apply_symm_apply,U.ht,ht,i.isIntertwining,V.ht,V.T.apply_symm_apply]⟩
  have hj (x) : Ω.val ((j-i) x) = 0 := by
    change Ω.val (V.T.symm (i (U.T x)) - i x) = 0
    rw [map_sub,← hy (V.T.symm _),V.T.apply_symm_apply,hci,sub_self]
  have hji : j-i = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero (j-i) with hinj|hz
    · obtain ⟨a,_,ha⟩ := extend _ hinj
      exfalso
      apply hℓ
      apply Subtype.ext
      ext x
      change ℓ.val x = 0
      rw [← ha,hj,mul_zero]
    · exact hz
  intro x
  have he : V.T.symm (i (U.T x)) = i x :=
    congrArg (fun f : (action D U.A).IntertwiningMap (action D V.A) => f x)
      (sub_eq_zero.mp hji)
  rw [← V.T.apply_symm_apply (i (U.T x)),he]

set_option maxHeartbeats 900000 in
/-- Turn an ordinary embedding into a twisted embedding, using the Whittaker
line of the actual standard induction. -/
def Embedding.ofWhittaker (L : Y.Columns) (hn : 0 < n)
    (ψ : letI := E.canonicalTopologicalData.topology; UnitaryAdditiveCharacter E.Carrier)
    (hX : letI := E.canonicalTopologicalData.topology
      X.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n))
    (hY : letI := E.canonicalTopologicalData.topology
      Y.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n))
    (hirr : (action E.canonicalTopologicalData X.A).IsIrreducible) (ht : X.θ = Y.θ)
    (i : (action E.canonicalTopologicalData X.A).IntertwiningMap (action E.canonicalTopologicalData Y.A)) (hi : Function.Injective i) :
    X.Embedding Y :=
  ⟨i, hi, ht, commute_of_functionals (upperUnipotent_isLimitOfCompactSubgroups E E.canonicalTopologicalData n)
    hX hY (L.whittakerLine hn ψ) hirr ht i hi⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex
