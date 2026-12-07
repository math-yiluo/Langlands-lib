import Langlands.Covering.GenuineBorelLiftConjugation
import Langlands.Covering.GenuineBorelColumnLift
import Langlands.Covering.BorelBruhatCosets
import Langlands.Group.GL.InversionRoots

/-! # Length-additive composition of Borel intertwining integrals on a central cover

For permutations `w₁`, `w₂` with `ℓ(w₁w₂) = ℓ(w₁) + ℓ(w₂)` (lengths are inversion counts), the
positions of `N_{w₁w₂} = N ∩ P_{w₁w₂} N⁻ P_{w₁w₂}⁻¹` split into those of `N_{w₁}` and those of the
conjugate `P_{w₁} N_{w₂} P_{w₁}⁻¹`, and multiplication `(q, n₁) ↦ q n₁` preserves the entry
measures. On a cover whose projection has central kernel of finite exponent, the lift of the
conjugate is the conjugate of the lift by the rational lift of `P_{w₁}`. Fubini's theorem then
gives `I_{w₁w₂} f (g) = I_{w₁} (I_{w₂} f) (g)` for the Borel intertwining integrals whenever the
integrand of `I_{w₁w₂} f (g)` is integrable (Kazhdan and Patterson, *Metaplectic forms*,
Proposition I.2.3 (a)). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField

universe u v

variable {r : ℕ}

section Patterns

variable (w₁ w₂ : Equiv.Perm (Fin r))

/-- The positions `(a, b)`, `a < b`, of the conjugate `P_{w₁} N_{w₂} P_{w₁}⁻¹`: the pair
`(w₁⁻¹ a, w₁⁻¹ b)` is an upper position whose order `w₂⁻¹` reverses. -/
abbrev weylConjugatePattern (a b : Fin r) : Prop :=
  a < b ∧ w₁⁻¹ a < w₁⁻¹ b ∧ w₂⁻¹ (w₁⁻¹ b) < w₂⁻¹ (w₁⁻¹ a)

/-- The conjugate pattern is transitive. -/
abbrev weylConjugateTransitive :
    ∀ ⦃i k j : Fin r⦄, weylConjugatePattern w₁ w₂ i k → weylConjugatePattern w₁ w₂ k j →
      weylConjugatePattern w₁ w₂ i j :=
  fun _ _ _ a b => ⟨a.1.trans b.1, a.2.1.trans b.2.1, b.2.2.trans a.2.2⟩

variable {w₁ w₂}

/-- For a length-additive product, the positions of `N_{w₁w₂}` are those of the conjugate
`P_{w₁} N_{w₂} P_{w₁}⁻¹` together with those of `N_{w₁}`. -/
theorem weylMinusPattern_mul_iff
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂) (a b : Fin r) :
    weylMinusPattern (w₁ * w₂)⁻¹ a b ↔
      weylConjugatePattern w₁ w₂ a b ∨ weylMinusPattern w₁⁻¹ a b := by
  have h := isInversionRoot_mul_iff hlen a b
  constructor
  · intro hab
    rcases h.1 hab with h₁ | h₂
    · exact Or.inr h₁
    · exact Or.inl ⟨hab.1, h₂⟩
  · rintro (hq | hp)
    · exact h.2 (Or.inr hq.2)
    · exact h.2 (Or.inl hp)

/-- The conjugate pattern and the positions of `N_{w₁}` are disjoint: `w₁⁻¹` keeps the order of
the first and reverses that of the second. -/
theorem weylConjugatePattern_disjoint (a b : Fin r) (hq : weylConjugatePattern w₁ w₂ a b)
    (hp : weylMinusPattern w₁⁻¹ a b) : False :=
  lt_asymm hq.2.1 hp.2

/-- For a length-additive product, `w₁` keeps the order of each position of `N_{w₂}`. -/
theorem weylPlusPattern_of_weylMinusPattern
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂) (i j : Fin r)
    (h : weylMinusPattern w₂⁻¹ i j) : weylPlusPattern w₁ i j :=
  ⟨h.1, lt_of_isInversionRoot_of_add hlen (k := i) (l := j) h⟩

/-- The positions of the conjugate pattern correspond to those of `N_{w₂}` by
`(a, b) ↦ (w₁⁻¹ a, w₁⁻¹ b)`. -/
def weylConjugateEntryEquiv
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂) :
    UnitriangularPatternEntry (weylConjugatePattern w₁ w₂) ≃
      UnitriangularPatternEntry (weylMinusPattern w₂⁻¹) where
  toFun ab := ⟨⟨(w₁⁻¹ ab.val.val.1, w₁⁻¹ ab.val.val.2), ab.property.2.1⟩,
    ⟨ab.property.2.1, ab.property.2.2⟩⟩
  invFun ij := ⟨⟨(w₁ ij.val.val.1, w₁ ij.val.val.2),
      (weylPlusPattern_of_weylMinusPattern hlen _ _ ij.property).2⟩,
    ⟨(weylPlusPattern_of_weylMinusPattern hlen _ _ ij.property).2,
      by simpa using ij.property.1, by simpa using ij.property.2⟩⟩
  left_inv ab := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv ij := by
    apply Subtype.ext
    apply Subtype.ext
    simp

variable {R : Type u} [CommRing R]

/-- For a length-additive product, `N_{w₂}` lies in the subgroup of upper unitriangular
matrices whose conjugate by `P_{w₁}` is upper unitriangular. -/
def weylMinusToPlus
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂) :
    WeylMinus R w₂⁻¹ →* WeylPlus R w₁ :=
  unitriangularPatternInclusion (weylPlusPattern_of_weylMinusPattern hlen)

/-- Conjugating the element of `N_{w₂}` with coordinates `X ∘ e⁻¹` by `P_{w₁}` gives the element
of the conjugate pattern with coordinates `X`. -/
theorem weylPlusConjugate_weylMinusToPlus
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (X : UnitriangularPatternEntry (weylConjugatePattern w₁ w₂) → R) :
    weylPlusConjugate w₁ (weylMinusToPlus hlen
        ((unitriangularPatternEquiv (weylMinusPattern w₂⁻¹) (weylMinusTransitive w₂⁻¹)).symm
          (X ∘ (weylConjugateEntryEquiv hlen).symm))) =
      ((unitriangularPatternEquiv (weylConjugatePattern w₁ w₂)
        (weylConjugateTransitive w₁ w₂)).symm X).val := by
  set y := (unitriangularPatternEquiv (R := R) (weylMinusPattern w₂⁻¹)
    (weylMinusTransitive w₂⁻¹)).symm (X ∘ (weylConjugateEntryEquiv hlen).symm) with hy
  apply unitriangularEntryEquiv.injective
  funext ab
  rw [unitriangularPatternEquiv_symm_entry, unitriangularEntryEquiv_apply, weylPlusConjugate_val,
    permutation_conjugate_entry]
  change y.val.val.val (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) = _
  by_cases hq : weylConjugatePattern w₁ w₂ ab.val.1 ab.val.2
  · rw [unitriangularPatternExtension, dite_eq_left hq]
    have hm : weylMinusPattern w₂⁻¹ (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) := ⟨hq.2.1, hq.2.2⟩
    have he : y.val.val.val (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) =
        unitriangularEntryEquiv y.val ⟨(w₁⁻¹ ab.val.1, w₁⁻¹ ab.val.2), hq.2.1⟩ := rfl
    rw [he, hy, unitriangularPatternEquiv_symm_entry, unitriangularPatternExtension, dite_eq_left hm,
      Function.comp_apply]
    congr 1
    apply (weylConjugateEntryEquiv hlen).injective
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [unitriangularPatternExtension, dite_eq_right hq]
    rcases lt_trichotomy (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) with hlt | heq | hgt
    · have hm : ¬ weylMinusPattern w₂⁻¹ (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) :=
        fun hm => hq ⟨ab.property, hlt, hm.2⟩
      have he : y.val.val.val (w₁⁻¹ ab.val.1) (w₁⁻¹ ab.val.2) =
          unitriangularEntryEquiv y.val ⟨(w₁⁻¹ ab.val.1, w₁⁻¹ ab.val.2), hlt⟩ := rfl
      rw [he, hy, unitriangularPatternEquiv_symm_entry, unitriangularPatternExtension, dite_eq_right hm]
    · exact absurd ((w₁⁻¹).injective heq) ab.property.ne
    · exact ((mem_upperUnipotent_iff _ _ _).1 y.val.property).1 _ _ hgt

end Patterns

section Reindex

/-- The integral for the product measure is unchanged when the coordinates are reindexed by an
equivalence. -/
theorem integral_pi_comp_equiv {ι ι' β : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace β]
    (e : ι ≃ ι') (μ : Measure β) [SigmaFinite μ] (F : (ι' → β) → ℂ) :
    ∫ Y : ι → β, F (Y ∘ e.symm) ∂(Measure.pi fun _ => μ) = ∫ X, F X ∂(Measure.pi fun _ => μ) :=
  (measurePreserving_arrowCongr' (fun _ : ι => μ) (fun _ : ι' => μ) e (MeasurableEquiv.refl β)
    (fun _ => MeasurePreserving.id μ)).integral_comp' F

/-- Reindexing the coordinates by an equivalence preserves integrability for the product
measure. -/
theorem integrable_pi_comp_equiv_iff {ι ι' β : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace β]
    (e : ι ≃ ι') (μ : Measure β) [SigmaFinite μ] (F : (ι' → β) → ℂ) :
    Integrable (fun Y : ι → β => F (Y ∘ e.symm)) (Measure.pi fun _ => μ) ↔
      Integrable F (Measure.pi fun _ => μ) :=
  (measurePreserving_arrowCongr' (fun _ : ι => μ) (fun _ : ι' => μ) e (MeasurableEquiv.refl β)
    (fun _ => MeasurePreserving.id μ)).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)

end Reindex

section Cover

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K

/-- A homomorphic lift compatible with the block lifts of `U` lifts the inclusion of the upper
unitriangular group: the projection of `l x` is `x`. -/
theorem IsCompatibleBorelLift.proj_apply {l : upperUnipotent r (Adeles K) →* E}
    (hl : IsCompatibleBorelLift U l) (x : upperUnipotent r (Adeles K)) : p (l x) = x.val := by
  let X := x.val.val
  have hX : borelMatrixUpperUnipotent X = x := unitriangularEntryEquiv.symm_apply_apply x
  have hcol (j : Fin r) :
      p (l (borelColumnUpperUnipotent X j)) = (borelColumnUpperUnipotent X j).val := by
    have h : l (borelColumnUpperUnipotent X j) =
        U.lift _ (Multiplicative.ofAdd (borelColumnBlock X j)) :=
      hl _ (Multiplicative.ofAdd (borelColumnBlock X j))
    rw [h]
    exact U.isUnipotentLift _ _
  have hlist : ∀ L : List (upperUnipotent r (Adeles K)), (∀ y ∈ L, p (l y) = y.val) →
      p (l L.prod) = L.prod.val := by
    intro L hL
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.prod_cons, map_mul, map_mul, hL y List.mem_cons_self,
        ih (fun z hz => hL z (List.mem_cons_of_mem y hz))]
      rfl
  rw [← hX, ← borelColumn_product]
  apply hlist
  intro y hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact hcol _

/-- The Borel intertwining integral as an integral over the coordinates of the minus pattern,
for a compatible homomorphic lift. -/
theorem borelIntertwiningIntegral_eq_pattern (l : upperUnipotent r (Adeles K) →* E)
    (hl : IsCompatibleBorelLift U l) (μ : Measure (Adeles K)) [SigmaFinite μ]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E) :
    borelIntertwiningIntegral U μ w f g =
      ∫ X, f ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
        l ((unitriangularPatternEquiv (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).symm X).val *
          g) ∂(Measure.pi fun _ => μ) := by
  rw [← integral_pi_comp_equiv (weylMinusEntryEquiv w⁻¹) μ]
  change ∫ Y, borelIntertwiningIntegrand U w f g Y ∂(Measure.pi fun _ => μ) = _
  congr 1
  funext Y
  exact borelIntertwiningIntegrand_eq_compatible U l hl w f g Y

/-- **Length-additive composition of the Borel intertwining integrals.** Let the projection `p`
have central kernel killed by a positive integer `n`, and let `l` be a homomorphic lift of the
adelic upper unitriangular group compatible with the block lifts of `U`. Let `μ` be a σ-finite
translation-invariant measure on `𝔸_K` and `w₁`, `w₂` permutations whose inversion counts add up
to that of `w₁w₂`. If the integrand of `I_{w₁w₂} f (g)` is integrable, then
`I_{w₁w₂} f (g) = I_{w₁} (I_{w₂} f) (g)`, the inner integral `I_{w₂} f` being Bochner's integral
at every point (Kazhdan and Patterson, Proposition I.2.3 (a)). -/
theorem borelIntertwiningIntegral_mul_of_add {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddLeftInvariant] {w₁ w₂ : Equiv.Perm (Fin r)}
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (f : E → ℂ) (g : E)
    (hint : Integrable (borelIntertwiningIntegrand U (w₁ * w₂) f g) (Measure.pi fun _ => μ)) :
    borelIntertwiningIntegral U μ (w₁ * w₂) f g =
      borelIntertwiningIntegral U μ w₁ (borelIntertwiningIntegral U μ w₂ f) g := by
  let eT := unitriangularPatternEquiv (R := Adeles K) (weylMinusPattern (w₁ * w₂)⁻¹)
    (weylMinusTransitive (w₁ * w₂)⁻¹)
  let eP := unitriangularPatternEquiv (R := Adeles K) (weylMinusPattern w₁⁻¹)
    (weylMinusTransitive w₁⁻¹)
  let eQ := unitriangularPatternEquiv (R := Adeles K) (weylConjugatePattern w₁ w₂)
    (weylConjugateTransitive w₁ w₂)
  let F : (UnitriangularPatternEntry (weylMinusPattern (w₁ * w₂)⁻¹) → Adeles K) → ℂ :=
    fun X => f ((s (GroupScheme.GeneralLinear.permGL K (w₁ * w₂)))⁻¹ * l (eT.symm X).val * g)
  have hFint : Integrable F (Measure.pi fun _ => μ) := by
    rw [← integrable_pi_comp_equiv_iff (weylMinusEntryEquiv (w₁ * w₂)⁻¹) μ F]
    refine hint.congr (ae_of_all _ fun Y => ?_)
    exact borelIntertwiningIntegrand_eq_compatible U l hl (w₁ * w₂) f g Y
  have hΦ := measurePreserving_unitriangularPatternProduct (R := Adeles K)
    (weylConjugatePattern w₁ w₂) (weylMinusPattern w₁⁻¹) (weylMinusPattern (w₁ * w₂)⁻¹)
    (weylConjugateTransitive w₁ w₂) (weylMinusTransitive w₁⁻¹) (weylMinusTransitive (w₁ * w₂)⁻¹)
    (weylMinusPattern_mul_iff hlen) weylConjugatePattern_disjoint μ
  set Φ := fun X : (UnitriangularPatternEntry (weylConjugatePattern w₁ w₂) → Adeles K) ×
      (UnitriangularPatternEntry (weylMinusPattern w₁⁻¹) → Adeles K) =>
    eT (unitriangularPatternProduct (weylConjugatePattern w₁ w₂) (weylMinusPattern w₁⁻¹)
      (weylMinusPattern (w₁ * w₂)⁻¹) (weylConjugateTransitive w₁ w₂) (weylMinusTransitive w₁⁻¹)
      (weylMinusTransitive (w₁ * w₂)⁻¹) (weylMinusPattern_mul_iff hlen) (eQ.symm X.1)
      (eP.symm X.2)) with hΦdef
  have hFΦ (X) : F (Φ X) = f ((s (GroupScheme.GeneralLinear.permGL K (w₁ * w₂)))⁻¹ *
      l (eQ.symm X.1).val * l (eP.symm X.2).val * g) := by
    simp only [F, Φ, Equiv.symm_apply_apply, unitriangularPatternProduct_val, map_mul, mul_assoc]
  have hint₂ : Integrable (fun z => F (Φ z)) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (hΦ.integrable_comp hFint.aestronglyMeasurable).2 hFint
  have hmid : ∫ X, F X ∂(Measure.pi fun _ => μ) =
      ∫ z, F (Φ z) ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    have h := integral_map (μ := (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      hΦ.measurable.aemeasurable (f := F) (by rw [hΦ.map_eq]; exact hFint.aestronglyMeasurable)
    rw [hΦ.map_eq] at h
    exact h
  rw [borelIntertwiningIntegral_eq_pattern U l hl μ, borelIntertwiningIntegral_eq_pattern U l hl μ]
  change ∫ X, F X ∂(Measure.pi fun _ => μ) = _
  rw [hmid, integral_prod_symm _ hint₂]
  congr 1
  funext XP
  rw [borelIntertwiningIntegral_eq_pattern U l hl μ,
    ← integral_pi_comp_equiv (weylConjugateEntryEquiv hlen) μ]
  congr 1
  funext XQ
  rw [hFΦ]
  have hc := borelLift_weylPlus_conjugate U hn hcent hpow l (hl.proj_apply U) w₁ (weylMinusToPlus hlen
    ((unitriangularPatternEquiv (weylMinusPattern w₂⁻¹) (weylMinusTransitive w₂⁻¹)).symm
      (XQ ∘ (weylConjugateEntryEquiv hlen).symm)))
  rw [weylPlusConjugate_weylMinusToPlus hlen XQ] at hc
  change _ = l ((eQ.symm XQ).val) at hc
  rw [← hc, permGL_eq_permutation, permGL_eq_permutation, permGL_eq_permutation, map_mul, map_mul]
  congr 1
  group
  rfl

end Cover

end Langlands.Covering.GenuineAutomorphic
