import Langlands.HarmonicAnalysis.CharacterSeparation
import Langlands.Representation.Induction.CompactQuotientTwistTrace
import Langlands.Representation.Induction.CompactQuotientProof
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Continuation of induced traces from unitary twists -/

noncomputable section

namespace Langlands.Induction

open HarmonicAnalysis MeasureTheory

section Separation

variable {A : Type*} [CommGroup A]

/-- Evaluation on the group of all abstract unitary characters. -/
def unitaryEvaluation (a : A) : (A →* Circle) →* ℂ where
  toFun χ := (χ a : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unitary characters separate points of any abelian group. -/
theorem exists_unitaryCharacter_ne_one {a : A} (ha : a ≠ 1) :
    ∃ χ : A →* Circle, χ a ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (show Additive.ofMul a ≠ (0 : Additive A) from ha)
  let j : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
      (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
        rintro x ⟨n, rfl⟩
        exact ⟨n, by simp⟩)
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
    change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 hx
    refine (AddCircle.coe_eq_zero_iff _).2 ⟨n, ?_⟩
    simp only [zsmul_one] at hn ⊢
    exact_mod_cast hn
  let χ : A →* Circle :=
    { toFun := fun x => AddCircle.toCircle (j (c (Additive.ofMul x)))
      map_one' := by simp
      map_mul' := by
        intro x y
        change AddCircle.toCircle (j (c (Additive.ofMul x + Additive.ofMul y))) = _
        simp only [map_add, AddCircle.toCircle_add] }
  refine ⟨χ, fun h => hc (hj (AddCircle.injective_toCircle one_ne_zero ?_))⟩
  rw [map_zero, AddCircle.toCircle_zero]
  exact h

/-- Dedekind independence on the group of unitary characters. -/
theorem unitaryEvaluations_linearIndependent :
    LinearIndependent ℂ (fun a : A => fun χ : A →* Circle => (χ a : ℂ)) := by
  apply (linearIndependent_monoidHom (A →* Circle) ℂ).comp unitaryEvaluation
  intro a b hab
  by_contra h
  obtain ⟨χ, hχ⟩ := exists_unitaryCharacter_ne_one (div_ne_one.mpr h)
  apply hχ
  rw [map_div, div_eq_one]
  exact Subtype.ext (DFunLike.congr_fun hab χ)

/-- A finite sum vanishing against every unitary character vanishes against
any weight depending only on the same group element. -/
theorem linearCombination_eq_zero_of_unitary {ι : Type*} (p : ι → A) (c : ι →₀ ℂ)
    (h : ∀ u : A →* Circle, Finsupp.linearCombination ℂ (fun i => (u (p i) : ℂ)) c = 0)
    (w : A → ℂ) : Finsupp.linearCombination ℂ (fun i => w (p i)) c = 0 := by
  have hz : Finsupp.mapDomain p c = 0 := by
    apply (unitaryEvaluations_linearIndependent (A := A)).finsuppLinearCombination_injective
    rw [Finsupp.linearCombination_mapDomain, map_zero]
    funext u
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using h u
  rw [← Function.comp_def w p, ← Finsupp.linearCombination_mapDomain, hz, map_zero]

end Separation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]

/-- For induction from a closed cocompact subgroup, vanishing on unitary
characters trivial on the kernel of a smooth unramified twist forces vanishing
at that twist. -/
theorem induced_distribution_eq_zero_of_unitaryTwists
    (P : Subgroup G) (hP : IsClosed (P : Set G))
    (σ : Representation ℂ P V) (hσ : IsAdmissible σ)
    [CompactSpace (LeftQuotient P)] (f : SchwartzBruhat G)
    (χ : P →* ℂˣ) (ho : IsOpen (χ.ker : Set P))
    (hc : ∀ H : Subgroup P, IsCompact (H : Set P) → H ≤ χ.ker)
    (hu : ∀ ψ : P →* ℂˣ, χ.ker ≤ ψ.ker → (∀ p, ‖(ψ p : ℂ)‖ = 1) →
      ∀ h : IsAdmissible (smoothInduced P (twist ψ σ)),
        Character.distribution μ (smoothInduced P (twist ψ σ)) h f = 0)
    (h : IsAdmissible (smoothInduced P (twist χ σ))) :
    Character.distribution μ (smoothInduced P (twist χ σ)) h f = 0 := by
  obtain ⟨c, hcoeff⟩ := exists_induced_distribution_twistCoefficients μ P hP σ hσ f
  rw [hcoeff χ hc h]
  refine linearCombination_eq_zero_of_unitary χ c ?_ (fun z : ℂˣ => (z : ℂ))
  intro u
  let ψ := Circle.toUnits.comp (u.comp χ)
  have hle : χ.ker ≤ ψ.ker := by
    intro p hp
    simp [MonoidHom.mem_ker, ψ, MonoidHom.mem_ker.mp hp]
  have hψ := smoothInduced_isAdmissible_of_compactSpace P _
    ((isAdmissible_twist_iff ψ σ (Subgroup.isOpen_mono hle ho)).mpr hσ)
  exact (hcoeff ψ (fun H hH => (hc H hH).trans hle) hψ).symm.trans
    (hu ψ hle (fun p => Circle.norm_coe _) hψ)

end Langlands.Induction
