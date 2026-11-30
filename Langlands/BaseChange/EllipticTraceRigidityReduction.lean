import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.EllipticTraceRigidityStatement
import Langlands.BaseChange.EllipticTraceDeterminationStatement
import Langlands.BaseChange.SupercuspidalEllipticPseudoCoefficient
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Localization
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Finite.AbelianNormalBrauer
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.AlgebraProof
import Langlands.Representation.Twist.SubquotientProof
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Elliptic character rigidity from elliptic trace determination

Average the elliptic trace identity over the characters of the finite determinant
quotient and take its terms with the central character of the reference supercuspidal
representation. Elliptic trace determination then transfers the filtered relation to
its pseudo-coefficient, which detects a twist isomorphic to the reference.
-/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory
open Langlands.FiniteRep.AbelianNormalBrauer
open scoped BigOperators IsMulCommutative

/-! ## Traces: twists, equivalences, central translates and central characters -/

section Traces

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem nontrivial_of_isIrreducible (ρ : Representation ℂ G V)
    (hρ : ρ.IsIrreducible) : Nontrivial V := by
  let := hρ
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Isomorphic representations, the target being nonzero, have the same central character. -/
private theorem centralCharacter_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ)
    {ω ω' : Subgroup.center G →* ℂˣ} (hω : HasCentralCharacterRep ρ ω)
    (hω' : HasCentralCharacterRep σ ω') : ω = ω' := by
  have h := hω.of_equiv e
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  ext z
  exact smul_left_injective ℂ hw ((h z w).symm.trans (hω' z w))

/-- A finite relation of traces on a class of test functions stable under central left
translation still holds after keeping only the terms with a given central character. -/
private theorem traceSum_filter_centralCharacter (μ : Measure G) [μ.IsHaarMeasure]
    (P : SchwartzBruhat G → Prop)
    (hP : ∀ (z : Subgroup.center G) (f : SchwartzBruhat G),
      P f → P (Hecke.TestFunction.leftTranslate (z : G) f))
    [DecidableEq (Subgroup.center G →* ℂˣ)]
    {I : Type*} [Fintype I] {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (ρ : ∀ i, Representation ℂ G (X i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (ω : I → Subgroup.center G →* ℂˣ) (hω : ∀ i, HasCentralCharacterRep (ρ i) (ω i))
    (a : I → ℂ)
    (h : ∀ f, P f → ∑ i, a i * Character.distribution μ (ρ i) (hρ i) f = 0)
    (ω₀ : Subgroup.center G →* ℂˣ) (f : SchwartzBruhat G) (hf : P f) :
    ∑ i ∈ Finset.univ.filter (fun i => ω i = ω₀),
      a i * Character.distribution μ (ρ i) (hρ i) f = 0 := by
  classical
  let char (ω : Subgroup.center G →* ℂˣ) : Subgroup.center G →* ℂ := (Units.coeHom ℂ).comp ω
  let b (i : I) := a i * Character.distribution μ (ρ i) (hρ i) f
  have htranslate (z : Subgroup.center G) : ∑ i, char (ω i) z * b i = 0 := by
    have he := h _ (hP z f hf)
    simp_rw [distribution_leftTranslate_of_scalar μ (ρ _) (hρ _) (z : G) _ (hω _ z)] at he
    simpa only [char, MonoidHom.comp_apply, Units.coeHom_apply, b, mul_left_comm] using he
  let span := Finsupp.linearCombination ℂ
    (fun χ : Subgroup.center G →* ℂ => (χ : Subgroup.center G → ℂ))
  have hspan : span (∑ i, Finsupp.single (char (ω i)) (b i)) = span 0 := by
    ext z
    simp only [span, map_sum, map_zero, Finsupp.linearCombination_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using htranslate z
  have hfinsupp :=
    (linearIndependent_monoidHom (Subgroup.center G) ℂ).finsuppLinearCombination_injective hspan
  have hcoeff := DFunLike.congr_fun hfinsupp (char ω₀)
  have hchar : Function.Injective char := fun ω ω' he =>
    MonoidHom.ext fun z => Units.ext (DFunLike.congr_fun he z)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hchar.eq_iff, Finsupp.coe_zero,
    Pi.zero_apply] at hcoeff
  rw [Finset.sum_filter]
  exact hcoeff

end Traces

/-! ## Rank zero -/

section RankZero

private theorem finrank_eq_one_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    {X : Type*} [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X)
    (hτ : τ.IsIrreducible) : Module.finrank ℂ X = 1 := by
  have : Nontrivial X := nontrivial_of_isIrreducible τ hτ
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hspan : ℂ ∙ v = ⊤ := by
    apply top_le_iff.mp
    rw [← span_range_orbit_eq_top hτ hv, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have hg : τ g = 1 := by rw [Subsingleton.elim g 1, map_one]
    simp only [hg, Module.End.one_apply, SetLike.mem_coe, Submodule.mem_span_singleton_self]
  rw [← finrank_top ℂ X, ← hspan, finrank_span_singleton hv]

/-- Two irreducible representations of a trivial group are isomorphic. -/
private theorem nonempty_equiv_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ G X) (σ : Representation ℂ G Y)
    (hτ : τ.IsIrreducible) (hσ : σ.IsIrreducible) : Nonempty (τ.Equiv σ) := by
  have hX := finrank_eq_one_of_subsingleton τ hτ
  have hY := finrank_eq_one_of_subsingleton σ hσ
  have : FiniteDimensional ℂ X := FiniteDimensional.of_finrank_eq_succ hX
  have : FiniteDimensional ℂ Y := FiniteDimensional.of_finrank_eq_succ hY
  let e := LinearEquiv.ofFinrankEq X Y (hX.trans hY.symm)
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  rw [Subsingleton.elim g 1, map_one, map_one]
  rfl

end RankZero

/-! ## The reduction -/

/-- Elliptic trace determination for families indexed in the field universe and with
carrier universes lifted to `max uV uW` implies the rigidity statement for independent
carrier universes `uV` and `uW`. -/
def EllipticTraceRigidityFromDeterminationStatement.{u, uV, uW} : Prop :=
  EllipticTraceDeterminationStatement.{u, u, max uV uW} →
    EllipticTraceRigidityStatement.{u, uV, uW}

/-- Finite character averaging and the supercuspidal pseudo-coefficient prove the reduction. -/
theorem ellipticTraceRigidityFromDetermination.{u, uV, uW} :
    EllipticTraceRigidityFromDeterminationStatement.{u, uV, uW} := by
  classical
  intro hE F _ _ _ _ _ n
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro H hH hfin V _ _ W _ _ π hπ π₀ hπ₀ hi hi₀ c hc μ _ htrace
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Rank zero: `GL_0(F)` is trivial.
    have : Subsingleton (GeneralLinear 0 F) := inferInstance
    refine ⟨1, fun _ _ => rfl, ?_⟩
    have hi₁ : (twist ((1 : Fˣ →* ℂˣ).comp GeneralLinear.determinant) π₀).IsIrreducible :=
      (isIrreducible_twist_iff _ π₀).mpr hi₀
    exact nonempty_equiv_of_subsingleton _ _ hi hi₁
  -- Positive rank.
  have := hfin
  let Q := Fˣ ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let : IsMulCommutative Q := IsMulCommutative.of_comm (mul_comm (G := Q))
  let : DiscreteTopology Q := QuotientGroup.discreteTopology hH
  let q := QuotientGroup.mk' H
  let d : GeneralLinear n F →* Q := q.comp GeneralLinear.determinant
  have hd : Continuous d :=
    QuotientGroup.continuous_mk.comp Matrix.GeneralLinearGroup.continuous_det
  have hdet (g : GeneralLinear n F) : d g = 1 ↔ GeneralLinear.determinant g ∈ H :=
    QuotientGroup.eq_one_iff _
  have hc' : IsClopen {g | d g = 1} := (isClopen_discrete ({1} : Set Q)).preimage hd
  let D := Q →* ℂˣ
  let : Fintype D := charFintype (A := Q)
  have hloc (χ : D) : IsLocallyConstant (fun g => (χ (d g) : ℂ)) :=
    (IsLocallyConstant.of_discrete (fun x : Q => (χ x : ℂ))).comp_continuous hd
  have hopen (χ : D) : IsOpen ((χ.comp d).ker : Set (GeneralLinear n F)) :=
    ((IsLocallyConstant.of_discrete (χ : Q → ℂˣ)).comp_continuous hd).isOpen_fiber 1
  let T₁ (χ : D) := twist (χ.comp d) π
  let T₂ (χ : D) := twist (χ.comp d) π₀
  have h₁ (χ : D) : IsAdmissible (T₁ χ) := (isAdmissible_twist_iff _ π (hopen χ)).mpr hπ
  have h₂ (χ : D) : IsAdmissible (T₂ χ) := (isAdmissible_twist_iff _ π₀ (hopen χ)).mpr hπ₀.1
  have hi₁ (χ : D) : (T₁ χ).IsIrreducible := (isIrreducible_twist_iff _ π).mpr hi
  have hi₂ (χ : D) : (T₂ χ).IsIrreducible := (isIrreducible_twist_iff _ π₀).mpr hi₀
  let tr₁ (χ : D) := Character.distribution μ (T₁ χ) (h₁ χ)
  let tr₂ (χ : D) := Character.distribution μ (T₂ χ) (h₂ χ)
  -- Averaging over the characters of `Fˣ/H`.
  have havg (f : SchwartzBruhat (GeneralLinear n F)) (hf : IsEllipticSupported f) :
      (∑ χ : D, tr₁ χ f) = c * ∑ χ : D, tr₂ χ f := by
    have hcut (g : GeneralLinear n F) (hg : ConcordanceLocalization.cutoff hc' f g ≠ 0) :
        f g ≠ 0 ∧ d g = 1 := by
      have hm : g ∈ Function.support (ConcordanceLocalization.cutoff hc' f) := hg
      rw [ConcordanceLocalization.support_cutoff] at hm
      exact hm
    have e := htrace (ConcordanceLocalization.cutoff hc' f) (fun g hg => hf g (hcut g hg).1)
      (fun g hg => (hdet g).mp (hcut g hg).2)
    change (∑ χ : D, Character.distribution μ (twist (χ.comp d) π) (h₁ χ) f) =
      c * ∑ χ : D, Character.distribution μ (twist (χ.comp d) π₀) (h₂ χ) f
    rw [sum_distribution_twists (Q := Q) d hc' hloc μ π hπ h₁ f,
      sum_distribution_twists (Q := Q) d hc' hloc μ π₀ hπ₀.1 h₂ f, e]
    ring
  -- All twists of `π` and of `π₀`, on a common carrier universe.
  let J := D ⊕ D
  let carriers : J → Type (max uV uW) :=
    Sum.elim (fun _ => ULift.{uW} V) (fun _ => ULift.{uV} W)
  let _ : ∀ j : J, AddCommGroup (carriers j) :=
    Sum.rec (motive := fun j : J => AddCommGroup (carriers j))
      (fun _ => (ULift.addCommGroup : AddCommGroup (ULift.{uW} V)))
      (fun _ => (ULift.addCommGroup : AddCommGroup (ULift.{uV} W)))
  let _ : ∀ j : J, Module ℂ (carriers j) :=
    Sum.rec (motive := fun j : J => Module ℂ (carriers j))
      (fun _ => (ULift.module' : Module ℂ (ULift.{uW} V)))
      (fun _ => (ULift.module' : Module ℂ (ULift.{uV} W)))
  let reps : (j : J) → Representation ℂ (GeneralLinear n F) (carriers j) :=
    Sum.rec (motive := fun j : J => Representation ℂ (GeneralLinear n F) (carriers j))
      (fun χ => universeLiftRepresentation.{uW} (T₁ χ))
      (fun χ => universeLiftRepresentation.{uV} (T₂ χ))
  have hr (j : J) : IsAdmissible (reps j) := by
    cases j with
    | inl χ => exact (isAdmissible_iff_of_equiv (universeLiftEquiv (T₁ χ))).mp (h₁ χ)
    | inr χ => exact (isAdmissible_iff_of_equiv (universeLiftEquiv (T₂ χ))).mp (h₂ χ)
  have hir (j : J) : (reps j).IsIrreducible := by
    cases j with
    | inl χ => exact (isIrreducible_iff_of_equiv (universeLiftEquiv (T₁ χ))).mp (hi₁ χ)
    | inr χ => exact (isIrreducible_iff_of_equiv (universeLiftEquiv (T₂ χ))).mp (hi₂ χ)
  have hleft (χ : D) (f : SchwartzBruhat (GeneralLinear n F)) :
      Character.distribution μ (reps (.inl χ)) (hr (.inl χ)) f = tr₁ χ f :=
    DFunLike.congr_fun (Character.distribution_eq_of_equiv μ (h₁ χ) (hr (.inl χ))
      (universeLiftEquiv (T₁ χ))).symm f
  have hright (χ : D) (f : SchwartzBruhat (GeneralLinear n F)) :
      Character.distribution μ (reps (.inr χ)) (hr (.inr χ)) f = tr₂ χ f :=
    DFunLike.congr_fun (Character.distribution_eq_of_equiv μ (h₂ χ) (hr (.inr χ))
      (universeLiftEquiv (T₂ χ))).symm f
  let coef : J → ℂ := Sum.elim (fun _ => 1) (fun _ => -c)
  have hzero (f : SchwartzBruhat (GeneralLinear n F)) (hf : IsEllipticSupported f) :
      ∑ j : J, coef j * Character.distribution μ (reps j) (hr j) f = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [coef, Sum.elim_inl, Sum.elim_inr, hleft, hright, one_mul, ← Finset.mul_sum]
    rw [havg f hf]
    ring
  -- Central characters.
  choose ω _ hω using fun j => (admissibleSchur_centralCharacter (reps j) (hr j) (hir j)).exists
  obtain ⟨ω₀, _, hω₀⟩ := (admissibleSchur_centralCharacter π₀ hπ₀.1 hi₀).exists
  have hωc (j : J) : HasCentralCharacterRep (reps j) (ω j) := hω j
  have hω₀c : HasCentralCharacterRep π₀ ω₀ := hω₀
  have : Nontrivial W := nontrivial_of_isIrreducible π₀ hi₀
  -- Keep the terms with the central character of `π₀`.
  have hfilt (f : SchwartzBruhat (GeneralLinear n F)) (hf : IsEllipticSupported f) :
      ∑ j ∈ Finset.univ.filter (fun j => ω j = ω₀),
        coef j * Character.distribution μ (reps j) (hr j) f = 0 :=
    traceSum_filter_centralCharacter μ (fun f => IsEllipticSupported f)
      (fun z f hf g hg => by
        have hg' : IsRegularElliptic ((z : GeneralLinear n F)⁻¹ * g) := hf _ hg
        simpa using isRegularElliptic_center_mul hg' z)
      reps hr ω hωc coef hzero ω₀ f hf
  let J' := {j : J // ω j = ω₀}
  have hsub (f : SchwartzBruhat (GeneralLinear n F)) :
      (∑ j : J', coef j.val * Character.distribution μ (reps j.val) (hr j.val) f) =
        ∑ j ∈ Finset.univ.filter (fun j => ω j = ω₀),
          coef j * Character.distribution μ (reps j) (hr j) f := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    rfl
  -- Elliptic trace determination, at the supercuspidal pseudo-coefficient of `π₀`.
  obtain ⟨f₀, hf₀O, hf₀one, hf₀zero⟩ :=
    supercuspidalEllipticPseudoCoefficient.{u, uW, max uV uW} F n hn π₀ hπ₀ hi₀ ω₀ hω₀c μ
  have hdetm := hE F n hn μ J' (fun j => carriers j.val) (fun j => reps j.val)
    (fun j => hr j.val) (fun j => hir j.val) (fun j => coef j.val)
    (fun f hf => (hsub f).trans (hfilt f hf)) f₀ hf₀O
  let p (j : J) : Prop := Nonempty ((reps j).Equiv π₀)
  have hval (j : J) :
      (if ω j = ω₀ then coef j * Character.distribution μ (reps j) (hr j) f₀ else 0) =
        coef j * (if p j then 1 else 0) := by
    by_cases hj : ω j = ω₀
    · simp only [hj, ↓reduceIte]
      by_cases he : p j
      · simp only [he, ↓reduceIte]
        rw [Character.distribution_eq_of_equiv μ (hr j) hπ₀.1 he.some, hf₀one]
      · simp only [he, ↓reduceIte]
        have hcc : HasCentralCharacterRep (reps j) ω₀ := hj ▸ hωc j
        have hz : Character.distribution μ (reps j) (hr j) f₀ = 0 :=
          hf₀zero (reps j) (hr j) (hir j) hcc (not_nonempty_iff.mp he)
        rw [hz]
    · have he : ¬ p j := fun ⟨e⟩ => hj (centralCharacter_eq_of_equiv e (hωc j) hω₀c)
      simp only [hj, he, ↓reduceIte, mul_zero]
  have hcount : ∑ j : J, coef j * (if p j then (1 : ℂ) else 0) = 0 := by
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => ω j = ω₀),
        coef j * Character.distribution μ (reps j) (hr j) f₀ = 0 := (hsub f₀).symm.trans hdetm
    rw [Finset.sum_filter] at h1
    exact (Finset.sum_congr rfl fun j _ => (hval j).symm).trans h1
  -- The trivial character gives a self-twist of `π₀`.
  have hT₂one : T₂ 1 = π₀ := by
    ext g x
    change ((1 : ℂˣ) : ℂ) • π₀ g x = π₀ g x
    simp
  have e₁₀ : (T₂ 1).Equiv π₀ := by
    rw [hT₂one]
    exact Representation.Equiv.refl π₀
  have hp₂ : p (.inr 1) := ⟨(universeLiftEquiv (T₂ 1)).symm.trans e₁₀⟩
  -- Some twist of `π` is isomorphic to `π₀`.
  have hex : ∃ χ : D, p (.inl χ) := by
    by_contra hno
    have hno' : ∀ χ : D, ¬ p (.inl χ) := fun χ hχ => hno ⟨χ, hχ⟩
    rw [Fintype.sum_sum_type] at hcount
    simp only [coef, Sum.elim_inl, Sum.elim_inr, one_mul, hno', ↓reduceIte,
      Finset.sum_const_zero, zero_add, ← Finset.mul_sum, Finset.sum_boole] at hcount
    have hcard : 0 < (Finset.univ.filter fun χ : D => p (.inr χ)).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩⟩
    have hne : ((Finset.univ.filter fun χ : D => p (.inr χ)).card : ℂ) ≠ 0 := by
      exact_mod_cast hcard.ne'
    exact mul_ne_zero (neg_ne_zero.mpr hc) hne hcount
  obtain ⟨χ, ⟨e⟩⟩ := hex
  have e₁ : (T₁ χ).Equiv π₀ := (universeLiftEquiv (T₁ χ)).trans e
  refine ⟨χ⁻¹.comp q, fun x hx => ?_, ?_⟩
  · change (χ (q x))⁻¹ = 1
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx, map_one, inv_one]
  · have hchar : (χ⁻¹.comp q).comp GeneralLinear.determinant = (χ.comp d)⁻¹ := by
      ext g
      rfl
    have e₂ := twistEquiv (χ.comp d)⁻¹ e₁
    rw [show twist (χ.comp d)⁻¹ (T₁ χ) = π from twist_inv_twist _ π] at e₂
    rw [hchar]
    exact ⟨e₂⟩

end Langlands.BaseChange
