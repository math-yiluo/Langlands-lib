import Langlands.BaseChange.KappaRefinedJacquetTraceExactness
import Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage
import Langlands.Representation.Parabolic.UpperRefinedJacquetAdmissibilityProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.LocalField.CharZeroPadicRealization

/-! # Constituent span for paired Levi and refined Jacquet traces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open CategoryTheory GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

set_option quotPrecheck false in
local notation "H" => (∀ i : Fin B.length, (S i).Levi F)

/-- Admissibility of the normalized refined Jacquet action in product coordinates. -/
theorem isAdmissible_normalizedRefinedJacquetProduct
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (B.Levi F) V) (hρ : IsAdmissible ρ) :
    IsAdmissible (normalizedRefinedJacquetProduct B S ρ) :=
  Langlands.isAdmissible_comp_continuousMulEquiv _
    (refinedLeviEquivContinuous F B S)
    (Parabolic.isAdmissible_normalizedRefinedJacquet
      (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) B S V ρ hρ)

variable [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
  [∀ i : Fin B.length, MeasurableSpace ((S i).Levi F)]
  [∀ i : Fin B.length, BorelSpace ((S i).Levi F)]
  (κ : Fˣ →* Circle)

set_option quotPrecheck false in
local notation "χ" => (fun m : B.Levi F => (leviKappaCharacter κ B m : ℂ))

/-- The two twisted distributions attached to an outer Levi endomorphism and its refined
Jacquet descent, using the specified Haar measures on the Levi and product of inner Levis. -/
def kappaRefinedJacquetTracePair
    (μ : Measure (B.Levi F)) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (Q : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hQ : Q.IsAdmissible)
    (A : Module.End ℂ Q)
    (hA : ∀ m, Q.representation m ∘ₗ A = χ m • (A ∘ₗ Q.representation m)) :
    Distribution (B.Levi F) × Distribution H :=
  (twistedDistribution μ Q.representation hQ A,
    twistedDistribution ν _ (isAdmissible_normalizedRefinedJacquetProduct B S _ hQ)
      (kappaRefinedJacquetEnd B S κ hA))

variable (μ : Measure (B.Levi F)) [μ.IsHaarMeasure]
  (ν : Measure (∀ i : Fin B.length, (S i).Levi F)) [ν.IsHaarMeasure]

private theorem twistedDistribution_zero_end
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (η : Measure G) [η.IsHaarMeasure] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) :
    twistedDistribution η ρ hρ 0 = 0 := by
  simpa only [zero_smul] using twistedDistribution_smul η ρ hρ 0 0

include S μ ν

private theorem tracePair_eq_zero_of_subsingleton
    (Q : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hQ : Q.IsAdmissible)
    (A : Module.End ℂ Q) (hA : ∀ m, Q.representation m ∘ₗ A = χ m • (A ∘ₗ Q.representation m))
    (hsub : Subsingleton Q) :
    kappaRefinedJacquetTracePair B S κ μ ν Q hQ A hA = 0 := by
  have hA₀ : A = 0 := LinearMap.ext fun _ => hsub.elim _ _
  have hJ₀ : kappaRefinedJacquetEnd B S κ hA = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ :=
      Jacquet.mk_surjective Q.representation (refinedUnipotent F B S) x
    change refinedJacquetMk B S Q.representation (A v) = 0
    rw [hA₀, LinearMap.zero_apply, map_zero]
  apply Prod.ext
  · change twistedDistribution μ Q.representation hQ A = 0
    rw [hA₀]
    exact twistedDistribution_zero_end μ Q.representation hQ
  · change twistedDistribution ν _ _ (kappaRefinedJacquetEnd B S κ hA) = 0
    rw [hJ₀, twistedDistribution_zero_end]

set_option maxHeartbeats 1600000 in
private theorem tracePair_mem_of_semisimple
    (L : Submodule ℂ (Distribution (B.Levi F) × Distribution H))
    (Q : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hQ : Q.IsAdmissible)
    [IsNoetherian (MonoidAlgebra ℂ (B.Levi F)) Q.representation.asModule]
    [IsSemisimpleModule (MonoidAlgebra ℂ (B.Levi F)) Q.representation.asModule]
    (A : Module.End ℂ Q) (hA : ∀ m, Q.representation m ∘ₗ A = χ m • (A ∘ₗ Q.representation m))
    (hspan : ∀ (D : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hD : D.IsAdmissible),
      D.IsIrreducible → SmoothRep.IsSubrepresentation D Q →
        ∀ AD hAD, kappaRefinedJacquetTracePair B S κ μ ν D hD AD hAD ∈ L) :
    kappaRefinedJacquetTracePair B S κ μ ν Q hQ A hA ∈ L := by
  classical
  obtain ⟨k, R, q, hR, hsum⟩ := exists_irreducible_diagonal_resolution Q.representation
  let π (i : Fin k) := (R i).toRepresentation
  let j (i : Fin k) : (π i).IntertwiningMap Q.representation :=
    ⟨(R i).toSubmodule.subtype, fun _ => rfl⟩
  let jJ (i : Fin k) := normalizedRefinedJacquetProductMap B S (j i)
  let qJ (i : Fin k) := normalizedRefinedJacquetProductMap B S (q i)
  let AD (i : Fin k) := (q i).toLinearMap ∘ₗ A ∘ₗ (j i).toLinearMap
  have hAD (i : Fin k) : ∀ m, π i m ∘ₗ AD i = χ m • (AD i ∘ₗ π i m) :=
    characterTwistedEnd_diagonal_covariance χ hA (j i) (q i)
  have hπ (i : Fin k) : IsAdmissible (π i) :=
    isAdmissible_of_injective (j i) Subtype.val_injective hQ
  have hsumJ : ∑ i, (jJ i).toLinearMap ∘ₗ (qJ i).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ :=
      Jacquet.mk_surjective Q.representation (refinedUnipotent F B S) x
    rw [LinearMap.sum_apply]
    change (∑ i, refinedJacquetMk B S Q.representation (j i (q i v))) =
      refinedJacquetMk B S Q.representation v
    rw [← map_sum]
    exact congrArg (refinedJacquetMk B S Q.representation) (by
      change (∑ i, (R i).toSubmodule.subtype ((q i).toLinearMap v)) = v
      simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hsum v)
  have hdiagJ (i : Fin k) :
      (qJ i).toLinearMap ∘ₗ kappaRefinedJacquetEnd B S κ hA ∘ₗ (jJ i).toLinearMap =
        kappaRefinedJacquetEnd B S κ (hAD i) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective (π i) (refinedUnipotent F B S) x
    rfl
  let D (i : Fin k) := SmoothRep.of (π i) (hπ i).1
  have hpair : kappaRefinedJacquetTracePair B S κ μ ν Q hQ A hA =
      ∑ i, kappaRefinedJacquetTracePair B S κ μ ν (D i) (hπ i) (AD i) (hAD i) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact twistedDistribution_eq_sum_diagonal μ _ hQ π hπ j q hsum A
    · rw [Prod.snd_sum]
      change twistedDistribution ν _ _ (kappaRefinedJacquetEnd B S κ hA) = _
      rw [twistedDistribution_eq_sum_diagonal ν _ _ _ (fun i =>
        isAdmissible_normalizedRefinedJacquetProduct B S (π i) (hπ i)) jJ qJ hsumJ]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hdiagJ]
        rfl
  rw [hpair]
  apply L.sum_mem
  intro i _
  exact hspan (D i) (hπ i)
    (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ (hR i))
    ⟨SmoothRep.ofHom (j i), Subtype.val_injective⟩ (AD i) (hAD i)

/-- The pair of outer and refined Jacquet twisted distributions of a finite-length
representation belongs to every subspace containing the corresponding pairs of its
irreducible subquotients with all determinant-covariant endomorphisms. -/
def KappaRefinedJacquetPairedSpanStatement : Prop :=
  ∀ (L : Submodule ℂ (Distribution (B.Levi F) × Distribution H))
    (Q : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hQ : Q.IsAdmissible),
    Q.HasFiniteLength →
    (∀ (D : SmoothRep.{0,u,uV} ℂ (B.Levi F)) (hD : D.IsAdmissible),
      D.IsIrreducible → SmoothRep.IsSubquotient D Q →
      ∀ AD hAD, kappaRefinedJacquetTracePair B S κ μ ν D hD AD hAD ∈ L) →
    ∀ A hA, kappaRefinedJacquetTracePair B S κ μ ν Q hQ A hA ∈ L

set_option maxHeartbeats 1600000 in
theorem kappaRefinedJacquetPairedSpan : KappaRefinedJacquetPairedSpanStatement.{u,uV} B S κ μ ν := by
  intro L Q hQ hlen hspan A hA
  refine characterTwistedEnd_socle_induction χ (fun _ => Circle.coe_ne_zero _)
    Q hQ hlen (fun C hC T hT => kappaRefinedJacquetTracePair B S κ μ ν C hC T hT ∈ L)
    ?_ ?_ ?_ A hA
  · intro C hC T hT hsub
    rw [tracePair_eq_zero_of_subsingleton B S κ μ ν C hC T hT hsub]
    exact L.zero_mem
  · rintro C hC hClen hsemi ⟨D, ⟨i, hi⟩, ⟨p, hp⟩⟩ T hT
    let := (isFiniteLength_iff_isNoetherian_isArtinian.mp hClen).1
    let := hsemi
    refine tracePair_mem_of_semisimple B S κ μ ν L C hC T hT ?_
    rintro E hE hirr ⟨j, hj⟩ AE hAE
    exact hspan E hE hirr
      (Classification.CuspidalProductContragredient.isSubquotient_of_injective_of_surjective
        (j ≫ i) (hi.comp hj) p hp) AE hAE
  · intro C hC R hU hD T hT hR hsub hquot
    let j := SmoothRep.hom (C.subtype R)
    let q := SmoothRep.hom (C.mkQ R)
    let U := subrepresentationRestrictEnd R T hR
    let D := quotientDescendEnd R T hR
    have hUcov := subrepresentationRestrictEnd_twisted (hS := hR) χ hT
    have hDcov := quotientDescendEnd_twisted (hS := hR) χ hT
    have hj := C.subtype_injective R
    have hq := C.mkQ_surjective R
    have hseq : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
      change LinearMap.range R.toSubmodule.subtype = LinearMap.ker R.toSubmodule.mkQ
      rw [Submodule.range_subtype, Submodule.ker_mkQ]
    have hjT : j.toLinearMap ∘ₗ U = T ∘ₗ j.toLinearMap := LinearMap.ext fun _ => rfl
    have hqT : q.toLinearMap ∘ₗ T = D ∘ₗ q.toLinearMap := LinearMap.ext fun _ => rfl
    have hpair : kappaRefinedJacquetTracePair B S κ μ ν C hC T hT =
        kappaRefinedJacquetTracePair B S κ μ ν (C.subrepresentation R) hU U hUcov +
          kappaRefinedJacquetTracePair B S κ μ ν (C.quotient R) hD D hDcov := by
      apply Prod.ext
      · exact twistedDistribution_shortExact μ hU hC hD j q hj hq hseq U T D hjT.symm hqT
      · exact kappaRefinedJacquetTraceExactness B S κ hUcov hT hDcov ν j q
          (isAdmissible_normalizedRefinedJacquetProduct B S _ hU)
          (isAdmissible_normalizedRefinedJacquetProduct B S _ hC)
          (isAdmissible_normalizedRefinedJacquetProduct B S _ hD)
          C.isSmooth hj hq hseq hjT hqT
    rw [hpair]
    exact L.add_mem hsub hquot

end Langlands.BaseChange
