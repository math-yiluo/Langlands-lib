import Langlands.Global.AdelicContinuedEqualLeviBruhat
import Langlands.Global.AdelicWeakPairingWeylAssembly
import Langlands.Global.AdelicWeakConstantTermEigenReduction

/-! # Inducing part of the weak Eisenstein constant term from the Bruhat expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions ImaginaryAxis
  AdelicSiegelFactors Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily StandardParabolicFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The needed application of the orthogonality of proper Eisenstein series to a relative
Bruhat term. The target intersection is proper in the target Levi. -/
def ProperTargetBruhatOrthogonalityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G))
    (hK : IsIwasawaCompact (fam.p fam.bot) K),
  IsMaximalCompactSubgroup F G K →
  (∀ Q, IsMaximalCompactSubgroup F (fam.M Q)
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
  IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (P Q : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
  IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (b : fam.StandardBruhatConstantTermData P Q) (w : b.FullSourceIndex), b.targetIndex w.val < Q →
  ∀ (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (term : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F (fam.P P))),
    range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → term lam = b.summand
      (fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)) w.val φ lam) →
    (∀ x : RealCharacterParameter F (fam.P P),
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (term (imaginaryParameter F (fam.P P) x))) →
    ∀ {n : ℕ} (full : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)),
      ∃ S : Set (Fin n → ℝ), IsOpen S ∧ Dense S ∧
        ∀ x ∈ S, fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
          (term (realChart full (imaginarySlice x)))

section Piece

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {P Q : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData P Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {φ : AdelicGroupPoints F G → ℂ}
  (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "Param" => ComplexCharacterParameter F (fam.P P)
local notation "Imaginary" => range (imaginaryParameter F (fam.P P))
local notation "Weyl" => relativeWeylGroup fam.i
local notation "hP" => fam.isIwasawaCompact_index hK P
local notation "hQ" => fam.isIwasawaCompact_index hK Q
local notation "hMin" => fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem equalLeviPieceFamily (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hMax : IsMaximalCompactSubgroup F G K) (hRho : IsClosedSubgroup rho)
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ)
    (w : (b.withIdentityLift).EqualLeviIndex) (term : Param → Fun) (D : Set Param)
    (hD : Imaginary ⊆ D) (hTerm : ∀ g, IsMeromorphicInCoordinatesOn (fun t => term t g) D)
    (hReg : ∃ R : ℝ, ∀ t, r.IsRegularParameter hA hT R t → term t = (b.withIdentityLift).summand hMin w.val.val φ t) :
    ∃ (c : fam.M Q ⟶ fam.M P) (π : fam.P Q ⟶ fam.M Q)
      (k : ℕ) (v : Fin k → Fun) (a : Fin k → Param → ℂ) (T : Set Param),
      fam.l Q ≫ π = 𝟙 (fam.M Q) ∧
      IsWeylConjugation (fam.p P) (fam.l P) (fam.p Q) (fam.l Q) ((b.withIdentityLift).lift w.val.val).val c ∧
      (∀ i, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
        (fam.p Q) (fam.iU Q) (fam.l Q) (v i)) ∧
      Imaginary ⊆ T ∧ IsOpenDenseInCoordinates T ∧
      (∀ i, IsMeromorphicInCoordinatesOn (a i) T) ∧
      (w.val.val.val = 1 → k = 1 ∧ ∀ i, v i = φ ∧ ∀ t, a i t = 1) ∧
      ∀ t ∈ Imaginary, term t = ∑ i, a i t • (hQ).parameterTwist (v i) (weylParameter (fam.l P) c π t) := by
  by_cases hw : w.val.val.val = 1
  · have hQP : Q = P := by
      apply Subtype.ext
      have hh := ((b.withIdentityLift).fullEndpoints_iff w.val.val).mp ⟨w.val.property, w.property⟩
      rw [hw, inv_one, map_one] at hh
      exact (Set.image_id _).symm.trans hh
    subst Q
    have he := (b.withIdentityLift).eq_identityIndex w hw
    subst w
    let π := ((fam.standardNestedLeviParabolic P P le_rfl).some).projection
    have hπ : fam.l P ≫ π = 𝟙 (fam.M P) :=
      ((fam.standardNestedLeviParabolic P P le_rfl).some).section_projection
    have hLift : ((b.withIdentityLift).lift (b.withIdentityLift).identityIndex.val.val).val = 1 :=
      congrArg Subtype.val (b.withIdentityLift_lift_of_eq_one (b.withIdentityLift).identityIndex.val.val rfl)
    have hConj : IsWeylConjugation (fam.p P) (fam.l P) (fam.p P) (fam.l P)
        ((b.withIdentityLift).lift (b.withIdentityLift).identityIndex.val.val).val (𝟙 (fam.M P)) := by
      refine ⟨inferInstance, ?_⟩
      rw [hLift, ← G.innerIso_inv_hom, inv_one, G.innerIso_one_hom, Category.comp_id, Category.id_comp]
    obtain ⟨R, hR⟩ := hReg
    have hF : FiniteDimensional ℂ Param := (hTerm 1).1
    refine ⟨𝟙 _, π, 1, fun _ => φ, fun _ _ => 1, univ, hπ, hConj, fun _ => hφ,
      subset_univ _, isOpenDenseInCoordinates_univ, fun _ => isMeromorphicInCoordinatesOn_const 1,
      fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
    intro t ht
    rw [weylParameter_one_self r π hπ, LinearMap.id_apply]
    simpa using b.continuedIdentitySummand_eq_twist hMin hP r hA hT hφ.1.2.1.1 hφ.1.1 hφ.2.1
      hD hTerm R hR t ht
  · obtain ⟨c, π, k, v, a, T, hπ, hConj, hv, hAxis, hTopen, ha, hEq⟩ :=
      (b.withIdentityLift).continuedEqualLeviBruhatSummand hMin hP hQ r hA hT rho hsmooth hcalc φ
        hExp hMax hRho hφ w term D hD hTerm hReg
    exact ⟨c, π, k, v, a, T, hπ, hConj, hv, hAxis, hTopen, ha, fun hh => (hw hh).elim, hEq⟩

end Piece

/-- The continued weak Bruhat formula, the finite equal-Levi intertwining expansion and
orthogonality of the proper-target terms give the inducing part of the weak constant term. -/
def EqualLeviInducingPartFromBruhatStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → IntertwiningSquareIntegrableExpansionStatement →
  ProperTargetBruhatOrthogonalityStatement → EqualLeviEisensteinInducingPartStatement

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem equalLeviInducingPartFromBruhat : EqualLeviInducingPartFromBruhatStatement := by
  classical
  intro hWeak hExp hProper F _ _ G _ _ _ fam K hK hMax hLevi hTorus N d rho hN hRho hsmooth hcalc
    P φ _ hφ r hi hw ht hA hT E D hD hE hReg n full
  let Idx := StandardIndex F G fam.i fam.ν
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  let hMin := fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)
  let b₀ (Q : Idx) := (fam.nonempty_standardBruhatConstantTermData P Q).some
  let b (Q : Idx) := (b₀ Q).withIdentityLift
  let Axis := range (imaginaryParameter F (fam.P P))
  let s (x : Fin n → ℝ) := realChart full (imaginarySlice x)
  have hs (x : Fin n → ℝ) : s x = imaginaryParameter F (fam.P P) (full x) := by
    change realChart full (imaginarySlice x) = _
    rw [show imaginarySlice x = (fun j => (x j : ℂ) * Complex.I) from funext fun _ => mul_comm _ _,
      realChart_I_mul]
  have hsAxis (x : Fin n → ℝ) : s x ∈ Axis := ⟨full x, (hs x).symm⟩
  choose term domains hAxis hTerms hRegular hAutomorphic hWeakTerm using fun Q : Idx =>
    hWeak F G fam P Q (b Q) K (fam.isIwasawaCompact_index hK P) hMin hMax hLevi rho hsmooth hRho
      φ hφ r hA hT E D hD hE hReg
  choose thresholds hChamber using hRegular
  choose c π k v a U hπ hConj hv hAxisU hU ha hIdentity hTermEq using
    fun (Q : Idx) (w : (b Q).EqualLeviIndex) =>
      equalLeviPieceFamily (b₀ Q) hK rho hsmooth hcalc r hA hT hExp hMax hRho hφ
        w (term Q w.val) (domains Q) (hAxis Q) (hTerms Q w.val) ⟨thresholds Q, fun t ht => hChamber Q t ht w.val⟩
  let Strict (Q : Idx) := {w : (b Q).FullSourceIndex // (b Q).targetIndex w.val ≠ Q}
  let : ∀ Q, Fintype (Strict Q) := fun _ => Fintype.ofFinite _
  choose S hS hDense hStrict using fun (Q : Idx) (w : Strict Q) =>
    hProper F G fam K hK hMax hLevi hTorus rho hN hRho hsmooth hcalc P Q φ hφ (b Q) w.val
      ((b Q).targetIndex_lt_of_not_equal w.val w.property) r hi hw ht hA hT
      (term Q w.val) (domains Q) (hAxis Q) (hTerms Q w.val)
      ⟨thresholds Q, fun t ht => hChamber Q t ht w.val⟩ (fun x => (hAutomorphic Q x w.val).1) full
  let Label (Q : Idx) := Σ w : (b Q).EqualLeviIndex, Fin (k Q w)
  let count (Q : Idx) := Fintype.card (Label Q)
  let encode (Q : Idx) : Label Q ≃ Fin (count Q) := Fintype.equivFin _
  let label (Q : Idx) (i : Fin (count Q)) := (encode Q).symm i
  let w₁ := (b P).identityIndex
  have hk₁ : k P w₁ = 1 := (hIdentity P w₁ rfl).1
  let i₁ : Fin (k P w₁) := ⟨0, by rw [hk₁]; exact Nat.zero_lt_one⟩
  let idLabel : Label P := ⟨w₁, i₁⟩
  let pt (Q : Idx) (i : Fin (count Q)) := (b Q).lift (label Q i).1.val.val
  let cv (Q : Idx) (i : Fin (count Q)) := c Q (label Q i).1
  let ret (Q : Idx) (i : Fin (count Q)) := π Q (label Q i).1
  let vectors (Q : Idx) (i : Fin (count Q)) := v Q (label Q i).1 (label Q i).2
  let coeff (Q : Idx) (i : Fin (count Q)) (z : Fin n → ℂ) :=
    a Q (label Q i).1 (label Q i).2 (realChart full z)
  let hol : Set (Fin n → ℂ) := ⋂ Q, ⋂ w : (b Q).EqualLeviIndex, (realChart full) ⁻¹' U Q w
  let gen : Set (Fin n → ℝ) := ⋂ Q, ⋂ w : Strict Q, S Q w
  have hGen (x : Fin n → ℝ) (hx : x ∈ gen) (Q : Idx) (w : Strict Q) : x ∈ S Q w :=
    mem_iInter.mp (mem_iInter.mp hx Q) w
  refine ⟨count, pt, cv, ret, vectors, coeff, hol, gen, encode P idLabel,
    isOpen_iInter_of_finite (fun Q => isOpen_iInter_of_finite (fun w => (hU Q w n (realChart full)).1)),
    ?_, isOpen_iInter_of_finite (fun Q => isOpen_iInter_of_finite (hS Q)), ?_,
    fun Q i => hπ Q (label Q i).1, fun Q i => hConj Q (label Q i).1,
    ?_, fun Q i => hv Q (label Q i).1 (label Q i).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_iInter.mpr fun Q => mem_iInter.mpr fun w => hAxisU Q w (hsAxis x)
  · exact dense_iInter_of_isOpen (fun Q => isOpen_iInter_of_finite (hS Q))
      (fun Q => dense_iInter_of_isOpen (hS Q) (hDense Q))
  · intro Q i
    let w := (label Q i).1
    change schemeWeylCharacterAction fam.i (QuotientGroup.mk ((b Q).lift w.val.val) :
      relativeWeylGroup fam.i)⁻¹ '' Q.val = P.val
    rw [(b Q).lift_spec]
    exact ((b Q).fullEndpoints_iff w.val.val).mp ⟨w.val.property, w.property⟩
  · intro Q i
    let w := (label Q i).1
    refine (isHolomorphicOn_iff_differentiableOn_scalar.mp ((ha Q w (label Q i).2).2 n
      (realChart full)).2.2.1).mono ?_
    exact fun z hz => mem_iInter.mp (mem_iInter.mp hz Q) w
  · change (QuotientGroup.mk ((b P).lift (label P (encode P idLabel)).1.val.val) :
      relativeWeylGroup fam.i) = 1
    rw [(b P).lift_spec]
    simp only [label, Equiv.symm_apply_apply, idLabel, w₁, StandardBruhatConstantTermData.identityIndex_val]
  · intro i hi
    have hClass : (label P i).1.val.val.val = 1 := by
      change (QuotientGroup.mk ((b P).lift (label P i).1.val.val) : relativeWeylGroup fam.i) = 1 at hi
      rwa [(b P).lift_spec] at hi
    have he : (label P i).1 = w₁ := (b P).eq_identityIndex (label P i).1 hClass
    apply (encode P).symm.injective
    simp only [Equiv.symm_apply_apply]
    change label P i = idLabel
    generalize label P i = l at he ⊢
    obtain ⟨w, j⟩ := l
    change w = w₁ at he
    subst w
    have hj : j = i₁ := Fin.ext (by have hj := j.isLt; have hi := i₁.isLt; omega)
    exact congrArg (fun j => (⟨w₁, j⟩ : Label P)) hj
  · exact (congrArg (fun l : Label P => v P l.1 l.2)
      ((encode P).symm_apply_apply idLabel)).trans ((hIdentity P w₁ rfl).2 i₁).1
  · intro x
    exact (congrArg (fun l : Label P => a P l.1 l.2 (s x))
      ((encode P).symm_apply_apply idLabel)).trans (((hIdentity P w₁ rfl).2 i₁).2 (s x))
  · intro x hx Q
    let lam₀ := s x
    let p := fun w : (b Q).FullSourceIndex => (b Q).targetIndex w.val = Q
    let retained : (AdelicGroupPoints F G → ℂ) := ∑ w : (b Q).EqualLeviIndex, term Q w.val lam₀
    let remainder : (AdelicGroupPoints F G → ℂ) := ∑ w : Strict Q, term Q w.val lam₀
    have hSum : (∑ w : (b Q).FullSourceIndex, term Q w lam₀) = retained + remainder := by
      let e : (b Q).EqualLeviIndex ⊕ Strict Q ≃ (b Q).FullSourceIndex := Equiv.sumCompl p
      rw [← e.sum_comp (fun w => term Q w lam₀), Fintype.sum_sum_type]
      rfl
    have hRetained : retained = ∑ i, coeff Q i (imaginarySlice x) •
        (fam.isIwasawaCompact_index hK Q).parameterTwist (vectors Q i)
          (weylParameter (fam.l P) (cv Q i) (ret Q i) lam₀) := by
      rw [← (encode Q).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ => (hTermEq Q w lam₀ (hsAxis x)).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (congrArg (fun l : Label Q => a Q l.1 l.2 lam₀ •
        (fam.isIwasawaCompact_index hK Q).parameterTwist (v Q l.1 l.2)
          (weylParameter (fam.l P) (c Q l.1) (π Q l.1) lam₀))
        ((encode Q).symm_apply_apply ⟨w, j⟩)).symm
    refine ⟨∑ w, term Q w lam₀, ?_, ?_⟩
    · change fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
        (E (s x)) (∑ w, term Q w (s x))
      rw [hs x]
      exact hWeakTerm Q (full x)
    · change fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc Q
        ((∑ w : (b Q).FullSourceIndex, term Q w lam₀) - _)
      rw [hSum, ← hRetained, add_sub_cancel_left]
      exact (fam.squareIntegrableOrthogonalSubmodule Q hK.isCompact rho hsmooth hcalc).sum_mem
        (fun w _ => hStrict Q w x (hGen x hx Q w))

end Langlands.Global
