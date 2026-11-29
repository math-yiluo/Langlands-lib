import Langlands.BaseChange.RegularSigmaLiftTransport
import Langlands.Representation.Category.UniverseLift

/-! # Regular σ-descent in rank zero

`GL_0` of any ring is the trivial group. On a one-point group with a finite measure `μ` the
integrated action of a test function `f` is `μ(G) f(1)` times the identity, so the character
of an admissible representation on `W` is `μ(G) f(1) dim W`, and concordance at the pair
`(1, 1)` compares the total masses of the two Haar measures. Therefore every irreducible
admissible representation of `GL_0(E)`, with any σ-intertwiner, is a regular σ-lift of the
trivial representation of `GL_0(F)` on `ℂ`.
-/

noncomputable section

set_option autoImplicit false

universe uG uV uW u v

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Subsingleton

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G]

/-- On a one-point space the integral of `g` against any measure `μ` is the real mass
`μ.real Set.univ`, coerced to `ℂ`, times the value of `g` at any point. The real mass is `0`
when `μ` is infinite, matching the Bochner integral of a non-integrable constant. -/
theorem integral_eq_measureReal_univ_mul_of_subsingleton {X : Type*} [MeasurableSpace X]
    [Subsingleton X] (μ : Measure X) (g : X → ℂ) (x : X) :
    ∫ y, g y ∂μ = (μ.real Set.univ : ℂ) * g x := by
  have hg : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
  rw [hg, integral_const, Complex.real_smul]

omit [IsTopologicalGroup G] in
/-- The point mass at the identity of a one-point group is a Haar measure. -/
theorem isHaarMeasure_dirac_one_of_subsingleton [MeasurableSpace G] :
    (Measure.dirac (1 : G)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [Measure.map_dirac' Subsingleton.measurable, Subsingleton.elim (g * 1) 1]
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Subsingleton.elim x 1] at hx
    rw [Measure.dirac_apply_of_mem hx]
    exact one_ne_zero

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The point mass at the identity of a one-point group is right invariant. -/
theorem isMulRightInvariant_dirac_one_of_subsingleton [MeasurableSpace G] :
    (Measure.dirac (1 : G)).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [Measure.map_dirac' Subsingleton.measurable, Subsingleton.elim (1 * g) 1]

/-- On a one-point group, the image of a finite nonzero measure on the coset space of any
subgroup is compatible with that measure and the point mass at the identity of the subgroup. -/
theorem isCompatible_map_mk_of_subsingleton [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    [(Measure.dirac (1 : H)).IsMulRightInvariant]
    (μG : Measure G) [IsFiniteMeasure μG] (hμG : μG ≠ 0) :
    IsCompatible H μG (Measure.dirac 1)
      (Measure.map (Quotient.mk _ : G → LeftQuotient H) μG) := by
  have hmk : Measurable (Quotient.mk _ : G → LeftQuotient H) := Subsingleton.measurable
  have hmass : (Measure.map (Quotient.mk _ : G → LeftQuotient H) μG).real Set.univ =
      μG.real Set.univ := by
    rw [Measure.real, Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ, Measure.real]
  have hconst (f : G → ℂ) : quotientAverage H (Measure.dirac 1) f =
      fun _ => quotientAverage H (Measure.dirac 1) f (Quotient.mk _ 1) :=
    funext fun q => congrArg _ (Subsingleton.elim q _)
  refine
    { nonzero := (Measure.map_ne_zero_iff hmk.aemeasurable).2 hμG
      regular := inferInstance
      right_invariant := fun g => ?_
      averaging_integrable := fun f _ _ => ?_
      integral_formula := fun f _ _ => ?_ }
  · have hid : (rightTranslate H g : LeftQuotient H → LeftQuotient H) = id :=
      funext fun q => Subsingleton.elim _ _
    rw [hid]
    exact MeasurePreserving.id _
  · rw [hconst f]
    exact integrable_const _
  · rw [integral_eq_measureReal_univ_mul_of_subsingleton _ _ (Quotient.mk _ 1),
      integral_eq_measureReal_univ_mul_of_subsingleton μG f 1, quotientAverage_mk,
      integral_eq_measureReal_univ_mul_of_subsingleton _ _ 1, hmass,
      probReal_univ (μ := Measure.dirac (1 : H))]
    simp

/-- On a one-point group, the integrated action of `f` is multiplication by `μ(G) f(1)`. -/
theorem integratedAction_eq_smul_id_of_subsingleton [MeasurableSpace G] [OpensMeasurableSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasure μ] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (f : SchwartzBruhat G) :
    Hecke.integratedAction μ ρ hρ f = ((μ.real Set.univ : ℂ) * f 1) • LinearMap.id := by
  ext v
  rw [Hecke.integratedAction_eq_sum_of_presentation μ ρ hρ f v ({()} : Finset Unit)
    (fun _ => Set.univ) (fun _ => f 1 • v) (fun _ _ => MeasurableSet.univ)
    (fun _ _ _ => measure_lt_top _ _) ?_]
  · simp [Measure.real, mul_smul]
  · intro x
    obtain rfl := Subsingleton.elim x 1
    simp

omit [IsTopologicalGroup G] in
/-- An admissible representation of a one-point group is finite-dimensional: the whole space
is fixed by the open subgroup `⊤`. -/
theorem finiteDimensional_of_isAdmissible_of_subsingleton {V : Type uV} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) : FiniteDimensional ℂ V := by
  have hfix : fixedVectors ρ (⊤ : OpenSubgroup G).toSubgroup = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    refine (Representation.mem_invariants _ v).2 fun g => ?_
    change ρ (g : G) v = v
    rw [Subsingleton.elim (g : G) 1, map_one, Module.End.one_apply]
  have hfin := hρ.2 ⊤
  rw [hfix] at hfin
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := V))

/-- On a one-point group, the character of an admissible representation at `f` is
`μ(G) f(1)` times the dimension. -/
theorem distribution_eq_of_subsingleton [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (f : SchwartzBruhat G) :
    Character.distribution μ ρ hρ f =
      (μ.real Set.univ : ℂ) * f 1 * (Module.finrank ℂ V : ℂ) := by
  have := finiteDimensional_of_isAdmissible_of_subsingleton hρ
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient,
    Character.finiteRankIntegratedAction_coe, integratedAction_eq_smul_id_of_subsingleton,
    map_smul, LinearMap.trace_id, smul_eq_mul]

end Subsingleton

section RankZero

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]

/-- In rank zero, concordance of `φ` and `f` compares the total masses: concordance at the
pair `(1, 1)`, for the point masses on the one-point centralizers, reads
`μE(GL_0(E)) φ(1) = μF(GL_0(F)) f(1)`. -/
theorem measureReal_univ_mul_eq_of_areConcordant_zero
    [MeasurableSpace (GeneralLinear 0 F)] [BorelSpace (GeneralLinear 0 F)]
    [MeasurableSpace (GeneralLinear 0 E)] [BorelSpace (GeneralLinear 0 E)]
    {σ : E ≃ₐ[F] E} {l : ℕ} {μF : Measure (GeneralLinear 0 F)} [IsFiniteMeasure μF]
    (hμF : μF ≠ 0) {μE : Measure (GeneralLinear 0 E)} [IsFiniteMeasure μE] (hμE : μE ≠ 0)
    {φ : GeneralLinear 0 E → ℂ} {f : GeneralLinear 0 F → ℂ}
    (h : AreConcordant σ l μF μE φ f) :
    (μE.real Set.univ : ℂ) * φ 1 = (μF.real Set.univ : ℂ) * f 1 := by
  have hγ : IsRegularSemisimple (1 : GeneralLinear 0 F) := by
    unfold IsRegularSemisimple
    rw [Matrix.charpoly_isEmpty]
    exact Polynomial.separable_one
  have hδγ : IsNormAssociated σ l (1 : GeneralLinear 0 E) 1 := ⟨1, Subsingleton.elim _ _⟩
  have := isHaarMeasure_dirac_one_of_subsingleton (G := sigmaCentralizer σ 0 1)
  have := isMulRightInvariant_dirac_one_of_subsingleton (G := sigmaCentralizer σ 0 1)
  have := isHaarMeasure_dirac_one_of_subsingleton (G := glCentralizer (1 : GeneralLinear 0 F))
  have := isMulRightInvariant_dirac_one_of_subsingleton
    (G := glCentralizer (1 : GeneralLinear 0 F))
  have hassoc : IsAssociatedMeasure σ l (1 : GeneralLinear 0 E) 1 (Measure.dirac 1)
      (Measure.dirac 1) := by
    refine ⟨1, Subsingleton.elim _ _, ?_⟩
    rw [Measure.map_dirac' Subsingleton.measurable, Measure.map_dirac' Subsingleton.measurable,
      Subsingleton.elim (baseChange F E 0 _) (1⁻¹ * _ * 1)]
  have key := h.2 1 1 hδγ hγ (Measure.dirac 1) (Measure.dirac 1) _ _
    (isCompatible_map_mk_of_subsingleton _ μE hμE)
    (isCompatible_map_mk_of_subsingleton _ μF hμF) hassoc
  unfold sigmaOrbitalIntegral orbitalIntegral twistedOrbitalIntegral at key
  rw [integral_eq_measureReal_univ_mul_of_subsingleton _ _ (Quotient.mk _ 1),
    integral_eq_measureReal_univ_mul_of_subsingleton _ _ (Quotient.mk _ 1),
    twistedOrbitFunction_mk, twistedOrbitFunction_mk] at key
  simp only [Measure.real, Measure.map_apply Subsingleton.measurable MeasurableSet.univ,
    Set.preimage_univ] at key ⊢
  rw [Subsingleton.elim (1 : GeneralLinear 0 E) (1⁻¹ * 1 * entrywiseAut σ 0 1),
    Subsingleton.elim (1 : GeneralLinear 0 F) (1⁻¹ * 1 * MonoidHom.id _ 1)]
  exact key

/-- On `GL_0(E)`, where `g^σ = g`, the identity map is a σ-intertwiner of every
representation. -/
def SigmaIntertwiner.rankZeroRefl (σ : E ≃ₐ[F] E) {W : Type uW} [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ (GeneralLinear 0 E) W) : SigmaIntertwiner σ 0 ρ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ W) fun g => by
    ext w
    change ρ g w = ρ (entrywiseAut σ 0 g) w
    rw [Subsingleton.elim (entrywiseAut σ 0 g) g]

omit [IsTopologicalRing F] in
variable (F) in
/-- The trivial representation of `GL_0(F)` on `ℂ` is admissible. -/
theorem isAdmissible_trivial_zero :
    IsAdmissible (Representation.trivial ℂ (GeneralLinear 0 F) ℂ) :=
  ⟨fun _ => ⟨⊤, fun _ => rfl⟩, fun _ => inferInstance⟩

omit [TopologicalSpace F] [IsTopologicalRing F] in
variable (F) in
/-- The trivial representation of `GL_0(F)` on `ℂ` is irreducible. -/
theorem isIrreducible_trivial_zero :
    (Representation.trivial ℂ (GeneralLinear 0 F) ℂ).IsIrreducible := by
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top
        (congrArg _root_.Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun S => ?_ }
  rcases eq_bot_or_eq_top S.toSubmodule with hS | hS
  · exact Or.inl (_root_.Subrepresentation.toSubmodule_injective hS)
  · exact Or.inr (_root_.Subrepresentation.toSubmodule_injective hS)

section LocalField

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

variable (F) in
/-- The trivial representation of `GL_0(F)` on `ℂ` is square-integrable modulo the center:
the central quotient is a point, so its matrix coefficients are constant. -/
theorem isSquareIntegrable_trivial_zero :
    IsSquareIntegrable (Representation.trivial ℂ (GeneralLinear 0 F) ℂ) := by
  let := centralQuotientMeasurableSpace F 0
  have := centralQuotientBorelSpace F 0
  have : Subsingleton (GeneralLinear 0 F ⧸ Subgroup.center (GeneralLinear 0 F)) :=
    (QuotientGroup.mk_surjective (s := Subgroup.center (GeneralLinear 0 F))).subsingleton
  intro μ _
  let c : UnitaryCentralCharacter (Representation.trivial ℂ (GeneralLinear 0 F) ℂ) :=
    { character := 1
      isOpen_ker := by simp
      norm_eq_one := fun _ => by simp
      acts := fun _ _ => by simp }
  refine ⟨isAdmissible_trivial_zero F, c, fun ℓ v => ?_⟩
  have hc : c.coefficientNorm ℓ v = fun _ => c.coefficientNorm ℓ v 1 :=
    funext fun x => congrArg _ (Subsingleton.elim x 1)
  rw [hc]
  exact memLp_const _

end LocalField

variable [T2Space (GeneralLinear 0 F)] [LocallyCompactSpace (GeneralLinear 0 F)]
  [TotallyDisconnectedSpace (GeneralLinear 0 F)]
  [T2Space (GeneralLinear 0 E)] [LocallyCompactSpace (GeneralLinear 0 E)]
  [TotallyDisconnectedSpace (GeneralLinear 0 E)]

/-- **Rank zero.** For an irreducible admissible representation `ρ` of `GL_0(E)` on `W`, `ρ`
with the identity σ-intertwiner is a regular σ-lift of the trivial representation of `GL_0(F)`
on `ℂ`, with constant `dim W`. -/
theorem isRegularSigmaLift_trivial_zero (σ : E ≃ₐ[F] E) (l : ℕ) {W : Type uW}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GeneralLinear 0 E) W}
    (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible) :
    IsRegularSigmaLift σ l (Representation.trivial ℂ (GeneralLinear 0 F) ℂ)
      (isAdmissible_trivial_zero F) ρ hρ (SigmaIntertwiner.rankZeroRefl σ ρ)
      (Module.finrank ℂ W : ℂ) := by
  have := finiteDimensional_of_isAdmissible_of_subsingleton hρ
  have : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have := (Submodule.subsingleton_iff ℂ).2 hW
    obtain ⟨S, T, hST⟩ := exists_pair_ne (_root_.Subrepresentation ρ)
    exact hST (_root_.Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  let : MeasurableSpace (GeneralLinear 0 F) := borel _
  have : BorelSpace (GeneralLinear 0 F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear 0 E) := borel _
  have : BorelSpace (GeneralLinear 0 E) := ⟨rfl⟩
  refine ⟨Nat.cast_ne_zero.2 Module.finrank_pos.ne', ?_⟩
  intro μF _ μE _ φ f hmatch _ _ _
  have hconc :=
    measureReal_univ_mul_eq_of_areConcordant_zero (NeZero.ne μF) (NeZero.ne μE) hmatch
  change twistedDistribution μE ρ hρ (1 : Module.End ℂ W) φ = _
  rw [twistedDistribution_one, distribution_eq_of_subsingleton,
    distribution_eq_of_subsingleton, hconc, Module.finrank_self, Nat.cast_one]
  ring

/-- **Regular σ-descent in rank zero.** Every irreducible admissible representation `ρ` of
`GL_0(E)` and every σ-intertwiner `A` of `ρ` admit an irreducible admissible
square-integrable representation `π` of `GL_0(F)`, on a space in any prescribed universe,
and a constant `c` with `IsRegularSigmaLift σ l π hπ ρ hρ A c`. -/
theorem exists_isRegularSigmaLift_zero [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (σ : E ≃ₐ[F] E) (l : ℕ) {W : Type uW}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GeneralLinear 0 E) W}
    (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible) (A : SigmaIntertwiner σ 0 ρ) :
    ∃ (V : Type uV) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (GeneralLinear 0 F) V) (hπ : IsAdmissible π) (c : ℂ),
      π.IsIrreducible ∧ IsSquareIntegrable π ∧ IsRegularSigmaLift σ l π hπ ρ hρ A c := by
  let π₀ := Representation.trivial ℂ (GeneralLinear 0 F) ℂ
  have h₀ := isRegularSigmaLift_trivial_zero (F := F) σ l hρ hI
  let eπ := universeLiftEquiv.{uV} π₀
  have hπ : IsAdmissible (universeLiftRepresentation.{uV} π₀) :=
    (isAdmissible_universeLift_iff _).2 (isAdmissible_trivial_zero F)
  have h₁ := h₀.transport hπ eπ hρ (Representation.Equiv.refl ρ)
  obtain ⟨c, hc⟩ := h₁.exists_of_isIrreducible hI A
  refine ⟨ULift.{uV} ℂ, inferInstance, inferInstance, _, hπ, c, ?_, ?_, hc⟩
  · exact (isIrreducible_universeLift_iff _).2 (isIrreducible_trivial_zero F)
  · exact (isSquareIntegrable_iff_of_equiv eπ).1 (isSquareIntegrable_trivial_zero F)

end RankZero

end Langlands.BaseChange
