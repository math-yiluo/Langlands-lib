import Langlands.Representation.Archimedean.CompactCircleIntertwiningBound
import Langlands.Representation.CyclicSpan
import Langlands.Representation.Exponents.SelectedWeightSplitting
import Langlands.Representation.FiniteQuotientSemisimplicity
import Langlands.Shimura.PEL.HarrisPacketSummandCochainCohomology
import Langlands.Shimura.PEL.HarrisPacketSummandCochainSource
import Langlands.Shimura.PEL.HarrisPacketSummandCohomologyEmbedding

/-! # The compact-type comparison for Harris summand cohomology -/

noncomputable section

open Algebra NumberField Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Archimedean

open private intertwining_mem_circleWeightSpace
  from Langlands.Representation.Archimedean.CompactCircleIntertwiningBound

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}

/-- In a semisimple module a nonzero vector in a one-dimensional circle
weight space generates an irreducible subrepresentation. -/
theorem isAtom_orbitSpan_of_circleWeightSpace_finrank_eq_one [FiniteDimensional ℂ V]
    (hρ : ρ.IsSemisimpleRepresentation) (c : Circle →* K) (m : ℤ)
    {v : V} (hv : v ∈ circleWeightSpace (fun z => ρ (c z)) m) (hv0 : v ≠ 0)
    (hm : finrank ℂ (circleWeightSpace (fun z => ρ (c z)) m) = 1) :
    IsAtom (Cyclic.orbitSpan ρ v) := by
  let U := Cyclic.orbitSpan ρ v
  have hvU : v ∈ U := Cyclic.mem_orbitSpan ρ v
  have hline : circleWeightSpace (fun z => ρ (c z)) m = Submodule.span ℂ {v} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [hm, finrank_span_singleton hv0]
  refine ⟨?_, ?_⟩
  · intro h
    change v ∈ Cyclic.orbitSpan ρ v at hvU
    rw [h] at hvU
    exact hv0 ((Submodule.mem_bot ℂ).mp hvU)
  intro A hAU
  let : ρ.IsSemisimpleRepresentation := hρ
  obtain ⟨B, hAB⟩ := exists_isCompl A
  let p := FiniteQuotientAveraging.projectionOfIsCompl ρ A B hAB
  have hpv := intertwining_mem_circleWeightSpace c p hv
  have hpA : p v ∈ A :=
    (FiniteQuotientAveraging.projectionOfIsCompl_isProj ρ A B hAB).1 v
  by_cases hp : p v = 0
  · have hvB : v ∈ B := (Submodule.projection_apply_eq_zero_iff
      (FiniteQuotientAveraging.isCompl_toSubmodule ρ hAB)).mp hp
    have hAB' : A ≤ B := hAU.le.trans (Cyclic.orbitSpan_le ρ v hvB)
    exact le_bot_iff.mp ((inf_eq_left.mpr hAB').symm.le.trans hAB.disjoint.le_bot)
  · rw [hline] at hpv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hpv
    have ha0 : a ≠ 0 := by
      intro h
      exact hp (by simpa only [h, zero_smul] using ha.symm)
    have hvA : v ∈ A := by
      change v ∈ A.toSubmodule
      rw [← inv_smul_smul₀ ha0 v, ha]
      exact A.toSubmodule.smul_mem _ hpA
    exact (hAU.not_ge (Cyclic.orbitSpan_le ρ v hvA)).elim

private theorem exists_nonzero_intertwiner_of_compactType_match
    (hρ : ρ.IsSemisimpleRepresentation) (U : Subrepresentation ρ)
    (T : Subrepresentation σ) (e : U.toRepresentation.Equiv T.toRepresentation)
    (x : T.toSubmodule) (hx : x ≠ 0) : ∃ f : ρ.IntertwiningMap σ, f ≠ 0 := by
  let : ρ.IsSemisimpleRepresentation := hρ
  obtain ⟨C, hC⟩ := exists_isCompl U
  let p := subrepresentationProjection U C (FiniteQuotientAveraging.isCompl_toSubmodule ρ hC)
  let i : T.toRepresentation.IntertwiningMap σ :=
    T.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  let f := i.comp (e.toIntertwiningMap.comp p)
  let y := e.symm x
  have hp : p (y : V) = y :=
    Submodule.projectionOnto_apply_left (FiniteQuotientAveraging.isCompl_toSubmodule ρ hC) y
  refine ⟨f, fun hf => hx (Subtype.ext ?_)⟩
  have hf' : f (y : V) = 0 := by rw [hf]; rfl
  change ((e (p (y : V))) : W) = 0 at hf'
  rw [hp, e.apply_symm_apply] at hf'
  exact hf'

end Langlands.Archimedean

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "Kc" => harrisUnitaryCompact n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "Matrices" => Places → Matrix (Fin n) (Fin n) ℂ
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "ξ" => ℂ ⊗[L] W
local notation "ρ" => harrisPacketSummandCochainSource D C coeff
local notation "κ" => restrictCompactAction P.compactAction S hK
local notation "κᵤ" => (κ).comp (ι).groupHom

local instance harrisPacketSummandCompactTypePlacesFintype : Fintype Places := Fintype.ofFinite Places

/-- The compact-type input for the circle comparison consists of a single
irreducible target type with a line at the specified weight, a matching
source type in the middle degree, and higher weights on the other types. -/
def HarrisPacketSummandCompactTypeMatch (c : Places → Fin n → ℤ) (m : ℤ) : Prop :=
  let γ := harrisUnitaryCompactDiagonalCircle d₀ c
  ∃ T : Subrepresentation κᵤ,
    IsAtom T ∧ FiniteDimensional ℂ T.toSubmodule ∧
    finrank ℂ (circleWeightSpace (V := T.toSubmodule) (fun z => T.toRepresentation (γ z)) m) = 1 ∧
    (∀ R : Subrepresentation κᵤ, IsAtom R → R ≠ T →
      ∃ (k : ℤ) (x : S), m < k ∧ x ≠ 0 ∧ x ∈ R ∧
        x ∈ circleWeightSpace (V := S) (fun z => κᵤ (γ z)) k) ∧
    ∃ U : Subrepresentation (ρ (n - 1)), Nonempty (U.toRepresentation.Equiv T.toRepresentation)

variable (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

set_option maxHeartbeats 3000000 in
/-- The compact-type comparison implies the summand cohomology formula
at the extremal weight computed from the coefficient and tangent action. -/
theorem exists_harrisPacketSummandCohomology_finrank_of_compactTypeMatch
    (hirr : IsIrreducibleCoefficient D coeff)
    (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation coeff) χ)
    (hPχ : HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹)
    (hP : P.IsUnitaryOnNormOne) (hπ : HasDualInfinitesimalCharacter D C coeff P)
    (c : Places → Fin n → ℤ) (hc : ∀ i, Function.Injective (c i)) :
    ∃ (v : Module.Dual ℂ ξ) (weight : Places → Fin n → ℂ) (l : ℤ),
      Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
        ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
        (fun i j => (c i j : ℝ)) weight v ∧
      (∑ i, ∑ j, weight i j * (c i j : ℂ)) = (l : ℂ) ∧
      (HarrisPacketSummandCompactTypeMatch D C coeff P S hK c
        (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l) →
        ∀ q : ℕ, finrank ℂ ((D.archimedeanPair C).tensorCohomology
          κ (restrictLieAction P.lie S hL) (D.coefficientKRepresentation C coeff)
          (D.coefficientLie coeff) q) = if q = n - 1 then 1 else 0) := by
  let : FiniteDimensional ℂ 𝔲 := inferInstanceAs (FiniteDimensional ℂ Matrices)
  have hweights := finrank_harrisPacketSummandCochainSourceCircle_topWeight (L := L) (W := W)
    D C coeff hirr (c := c) hc
  obtain ⟨v, weight, l, hv, hl, htop, habove⟩ := hweights
  refine ⟨v, weight, l, hv, hl, ?_⟩
  let γ := harrisUnitaryCompactDiagonalCircle d₀ c
  let m := harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l
  intro hmatch q
  obtain ⟨T, hT, hTfin, hTline, hother, U, ⟨e⟩⟩ := hmatch
  let : FiniteDimensional ℂ T.toSubmodule := hTfin
  let Tm := circleWeightSpace (V := T.toSubmodule) (fun z => T.toRepresentation (γ z)) m
  have htpos : 0 < finrank ℂ Tm := by
    exact hTline.symm ▸ Nat.zero_lt_one
  let : Nontrivial ↥Tm := Module.nontrivial_of_finrank_pos htpos
  obtain ⟨x, hx⟩ := exists_ne (0 : Tm)
  have hxT : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  let eCoh := harrisPacketSummandCohomologyEquivIntertwiners D C coeff P S hK hL χ hχ hPχ hP hπ q
  have hdim := eCoh.finrank_eq
  let hsem (p : ℕ) := isSemisimple_harrisPacketSummandCochainSource D C coeff p
  have hupper : finrank ℂ ((ρ q).IntertwiningMap κᵤ) ≤ if q = n - 1 then 1 else 0 := by
    have h := finrank_intertwiningMap_le_of_circleWeightBound γ (hsem q) T hT m
      (habove q) hother ⟨x.val, x.property, hxT⟩
    exact h.trans_eq ((congrArg₂ Nat.mul (htop q) hTline).trans (Nat.mul_one _))
  apply hdim.trans
  by_cases hq : q = n - 1
  · subst q
    let : FiniteDimensional ℂ _ :=
      finiteDimensional_harrisSummandCohomology P hP hPχ S hK hL coeff (n - 1)
    let : FiniteDimensional ℂ ((ρ (n - 1)).IntertwiningMap κᵤ) :=
      Module.Finite.equiv eCoh
    obtain ⟨f, hf⟩ := exists_nonzero_intertwiner_of_compactType_match (hsem (n - 1)) U T e x.val hxT
    have hpos : 0 < finrank ℂ ((ρ (n - 1)).IntertwiningMap κᵤ) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨f, hf⟩
    exact (le_antisymm (hupper.trans_eq (ite_eq_left rfl))
      (Nat.succ_le_of_lt hpos)).trans (ite_eq_left rfl).symm
  · exact (Nat.le_zero.mp (hupper.trans_eq (ite_eq_right hq))).trans (ite_eq_right hq).symm

end Langlands.Shimura.KottwitzReal
