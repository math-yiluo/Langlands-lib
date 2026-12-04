import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.FieldLisseMorphisms
import Langlands.Correspondence.Laumon.SlopeLineTwist
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.HenniartLadicInduction
import Langlands.Correspondence.HenniartLadicInductionModel

/-!
# Slopes of lisse sheaves on the punctured end traits

For an arithmetic lisse sheaf `W` on a punctured end trait, Laumon's slope summands (Laumon 1987,
(2.1.2.4)–(2.1.2.5), p. 152) are computed on its monodromy restricted to the Galois group of the
completion `LaurentSeries k` along `completionRestriction k`, as in `localFourierInputSlopes`.
This module records the dimensions of these summands (`endSlopeDim`), expresses the rank and
the Swan conductor through them, shows that they only depend on the monodromy up to
equivalence, and splits off the part of slopes `< c` of a lisse sheaf as a retract.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open ValuativeRel

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "Γc" => Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)

/-- The monodromy of a lisse sheaf on a punctured end, restricted to the absolute Galois group of
`LaurentSeries k` along `completionRestriction k`. -/
abbrev endCompletedMonodromy (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    FiniteRepresentation.{0, u, u + 1} E Γc :=
  (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).restrict
    (completionRestriction k)

/-- The same restricted monodromy, bundled on the stalk itself. -/
abbrev endCompletedRep (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    FiniteRepresentation.{0, u, u + 1} E Γc :=
  FiniteRepresentation.of
    ((fieldMonodromy ℓ (endField k) (endGenericClosure k) W).comp (completionRestriction k))

omit [Fintype k] in
/-- The two bundlings of the restricted monodromy agree. -/
def endCompletedRepEquiv (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    FiniteRepresentation.Equiv (endCompletedMonodromy W) (endCompletedRep W) := by
  change Representation.Equiv
    ((fieldMonodromy ℓ (endField k) (endGenericClosure k) W).comp (completionRestriction k))
    ((fieldMonodromy ℓ (endField k) (endGenericClosure k) W).comp (completionRestriction k))
  exact Representation.Equiv.refl _

/-- The dimension of the slope-`μ` summand of the completed monodromy. -/
abbrev endSlopeDim (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) (μ : ℝ) : ℕ :=
  Module.finrank E (slopeSummand (MonoidHom.id Γc) (endCompletedMonodromy W) μ)

theorem endSlopeDim_eq_rep (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) (μ : ℝ) :
    endSlopeDim W μ =
      Module.finrank E (slopeSummand (MonoidHom.id Γc) (endCompletedRep W) μ) :=
  finrank_slopeSummand_of_equiv _ (endCompletedRepEquiv W) μ

section Ladic

omit [Fintype k] in
theorem isLadicContinuous_endCompletedRep
    (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    IsLadicContinuous ℓ (endCompletedRep W) :=
  (LocalNumerical.isLadicContinuous_restrict ℓ (completionRestriction k)
    (henselianCompletionGalois k).continuous
    ((ladicFieldMonodromyStatement.{u, u + 1}.1 ℓ (endField k) (endGenericClosure k)).1 W).1).of_equiv
    ℓ (endCompletedRepEquiv W)

omit [Fintype k] in
theorem isLadicDefinedOverFiniteExtension_endCompletedRep
    (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    IsLadicDefinedOverFiniteExtension ℓ (endCompletedRep W) :=
  (LocalNumerical.isLadicDefinedOverFiniteExtension_restrict ℓ (completionRestriction k)
    ((ladicFieldMonodromyStatement.{u, u + 1}.1 ℓ (endField k) (endGenericClosure k)).1 W).2).of_equiv
    ℓ (endCompletedRepEquiv W)

omit [Fintype k] in
/-- `ℓ` is nonzero in the residue field of `LaurentSeries k`. -/
theorem natCast_ne_zero_residue_endCompletion [Finite k] [Fact (ringChar k ≠ ℓ)] :
    ((ℓ : ℕ) : 𝓀[LaurentSeries k]) ≠ 0 := by
  have hk : (ℓ : k) ≠ 0 := fun h => (Fact.out : ringChar k ≠ ℓ)
    ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar k) Fact.out).mp
      ((CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h))
  intro h
  apply hk
  simpa only [map_natCast, map_zero] using congrArg (LocalField.Laurent.residueEquiv k) h

variable [Fact (ringChar k ≠ ℓ)]

/-- The properties of the slope decomposition of `SlopesExactStatement`, for the completed
monodromy of a lisse sheaf on a punctured end. -/
theorem endSlopes_exact (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    (slopeSupport (MonoidHom.id Γc) (endCompletedRep W)).Finite ∧
      DirectSum.IsInternal (slopeSummand (MonoidHom.id Γc) (endCompletedRep W)) ∧
      ∀ (μ : ℝ) (σ : Γc), ∀ v ∈ slopeSummand (MonoidHom.id Γc) (endCompletedRep W) μ,
        (endCompletedRep W).representation σ v ∈
          slopeSummand (MonoidHom.id Γc) (endCompletedRep W) μ := by
  obtain ⟨h1, h2, h3, -⟩ := (slopesExact (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ℓ
    natCast_ne_zero_residue_endCompletion Γc (MonoidHom.id _) Topology.IsEmbedding.id
    (fun x _ => ⟨x, rfl⟩)).1 _ (isLadicContinuous_endCompletedRep W)
    (isLadicDefinedOverFiniteExtension_endCompletedRep W)
  exact ⟨h1, h2, h3⟩

/-- The slope dimensions have finite support. -/
theorem endSlopeDim_support_finite (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    (Function.support (endSlopeDim W)).Finite :=
  (endSlopes_exact W).1.subset fun μ hμ h => hμ (by rw [endSlopeDim_eq_rep, h, finrank_bot])

/-- The rank is the sum of the slope dimensions. -/
theorem rank_eq_finsum_endSlopeDim (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).rank =
      ∑ᶠ μ, endSlopeDim W μ := by
  simp_rw [endSlopeDim_eq_rep]
  exact finrank_eq_finsum_of_isInternal _ (endSlopes_exact W).2.1

end Ladic

/-- The Swan conductor is the weighted sum of the slope dimensions. -/
theorem ladicSwan_endCompletedMonodromy (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy W) = ∑ᶠ μ, μ * (endSlopeDim W μ : ℝ) :=
  rfl

/-- The rank as a sum of slope dimensions over a finite set containing the slopes. -/
theorem rank_eq_sum_endSlopeDim [Fact (ringChar k ≠ ℓ)]
    (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) {T : Finset ℝ}
    (hT : Function.support (endSlopeDim W) ⊆ T) :
    ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).rank : ℝ) =
      ∑ μ ∈ T, (endSlopeDim W μ : ℝ) := by
  rw [rank_eq_finsum_endSlopeDim, finsum_eq_sum_of_support_subset _ hT]
  push_cast
  rfl

/-- The Swan conductor as a weighted sum of slope dimensions over a finite set containing the
slopes. -/
theorem ladicSwan_eq_sum_endSlopeDim (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k))))
    {T : Finset ℝ} (hT : Function.support (endSlopeDim W) ⊆ T) :
    ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy W) =
      ∑ μ ∈ T, μ * (endSlopeDim W μ : ℝ) := by
  rw [ladicSwan_endCompletedMonodromy]
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => hT fun h => hμ ?_
  simp [h]

/-- Lisse sheaves with the same slope dimensions have the same Swan conductor. -/
theorem ladicSwan_eq_of_endSlopeDim_eq {W W' : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (h : ∀ μ, endSlopeDim W μ = endSlopeDim W' μ) :
    ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy W) =
      ladicSwan (MonoidHom.id Γc) (endCompletedMonodromy W') := by
  rw [ladicSwan_endCompletedMonodromy, ladicSwan_endCompletedMonodromy]
  simp_rw [h]

/-- Equivalent monodromy representations have the same slope dimensions. -/
theorem endSlopeDim_of_equiv {W W' : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (e : FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W')) (μ : ℝ) :
    endSlopeDim W μ = endSlopeDim W' μ :=
  finrank_slopeSummand_of_equiv _ (FiniteRepresentation.restrictEquiv _ e) μ

/-- A lisse sheaf has all slopes `< 1` exactly when its slope dimensions vanish from `1` on. -/
theorem endLisseSlopesLessThanOne_iff (W : LocalFourierEndLisse k ℓ .dualInfinity) :
    endLisseSlopesLessThanOne k ℓ W ↔ ∀ μ : ℝ, 1 ≤ μ → endSlopeDim W μ = 0 := by
  constructor
  · intro h μ hμ
    by_contra hne
    have hmem : μ ∈ localFourierInputSlopes (e := .dualInfinity) W := fun hb =>
      hne (by
        show Module.finrank E (slopeSummand (MonoidHom.id Γc) (endCompletedMonodromy W) μ) = 0
        rw [hb, finrank_bot])
    exact absurd (h hmem) (not_lt.mpr hμ)
  · intro h μ hμ
    by_contra hlt
    exact hμ (Submodule.finrank_eq_zero.mp (h μ (not_lt.mp hlt)))

section RetractAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type u} [Group H] (f : H →* (Ω ≃ₐ[K] Ω))

/-- Slope summands of a retract onto the part of slopes `< c`: if `i : B → A` and `p : A → B`
are intertwiners with `p ∘ i = id`, `i` has image the sum of the slope summands of `A` of
slopes `< c`, and this sum meets the sum of the others trivially, then the slope summands of `B`
have the dimensions of those of `A` below `c` and vanish from `c` on. -/
theorem finrank_slopeSummand_of_retract {A B : FiniteRepresentation.{0, u, u + 1} E H}
    (i : B.representation.IntertwiningMap A.representation)
    (p : A.representation.IntertwiningMap B.representation)
    (hpi : ∀ x, p (i x) = x) (c : ℝ)
    (hrange : LinearMap.range i.toLinearMap = ⨆ (μ : ℝ) (_ : μ < c), slopeSummand f A μ)
    (hdisj : Disjoint (⨆ (μ : ℝ) (_ : μ < c), slopeSummand f A μ)
      (⨆ (μ : ℝ) (_ : ¬ μ < c), slopeSummand f A μ)) (μ : ℝ) :
    Module.finrank E (slopeSummand f B μ) =
      if μ < c then Module.finrank E (slopeSummand f A μ) else 0 := by
  have hi : Function.Injective i.toLinearMap := fun x y h => by
    rw [← hpi x, ← hpi y]
    exact congrArg p h
  have hfin : Module.finrank E (slopeSummand f B μ) =
      Module.finrank E ((slopeSummand f B μ).map i.toLinearMap) :=
    (Submodule.equivMapOfInjective _ hi _).finrank_eq
  have hBA : (slopeSummand f B μ).map i.toLinearMap ≤
      slopeSummand f A μ ⊓ ⨆ (μ : ℝ) (_ : μ < c), slopeSummand f A μ := by
    refine le_inf (slopeSummand_map_le f i μ) ?_
    rw [← hrange]
    exact LinearMap.map_le_range
  split_ifs with hμ
  · have hAU : slopeSummand f A μ ≤ ⨆ (μ : ℝ) (_ : μ < c), slopeSummand f A μ :=
      le_iSup₂_of_le μ hμ le_rfl
    have hAB : slopeSummand f A μ ≤ (slopeSummand f B μ).map i.toLinearMap := by
      intro v hv
      obtain ⟨x, hx⟩ : v ∈ LinearMap.range i.toLinearMap := hrange ▸ hAU hv
      refine ⟨x, ?_, hx⟩
      have hp : (slopeSummand f A μ).map p.toLinearMap ≤ slopeSummand f B μ :=
        slopeSummand_map_le f p μ
      have : p.toLinearMap v = x := by
        rw [← hx]
        exact hpi x
      rw [← this]
      exact hp ⟨v, hv, rfl⟩
    rw [hfin, le_antisymm (hBA.trans inf_le_left) hAB]
  · have hAU' : slopeSummand f A μ ≤ ⨆ (μ : ℝ) (_ : ¬ μ < c), slopeSummand f A μ :=
      le_iSup₂_of_le μ hμ le_rfl
    have hbot : (slopeSummand f B μ).map i.toLinearMap = ⊥ :=
      eq_bot_iff.2 (hBA.trans (le_trans (inf_le_inf_right _ hAU')
        (by rw [inf_comm]; exact hdisj.le_bot)))
    rw [hfin, hbot, finrank_bot]

end RetractAlgebra

section Retract

variable [Fact (ringChar k ≠ ℓ)]

/-- The stalk map of a morphism of lisse sheaves, as an intertwiner of the completed
monodromies. -/
def endCompletedIntertwining {W W' : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))}
    (a : W ⟶ W') :
    (endCompletedRep W).representation.IntertwiningMap (endCompletedRep W').representation where
  toLinearMap := lisseStalkMap ℓ (endField k) (endGenericClosure k) a
  isIntertwining' σ := LinearMap.ext fun v =>
    lisseStalkMap_fieldMonodromy ℓ a (completionRestriction k σ) v

/-- **The part of slopes `< c` as a retract.** For every lisse sheaf `W` on a punctured end and
every real `c`, there is a retract `W'` of `W` whose slope summands have the dimensions of those
of `W` below `c` and vanish from `c` on. -/
theorem exists_endLisseSlopeRetract (W : ProEtale.LisseSheaf ℓ (Spec (.of (endField k))))
    (c : ℝ) :
    ∃ (W' : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) (i : W' ⟶ W) (p : W ⟶ W'),
      i ≫ p = 𝟙 W' ∧ ∀ μ, endSlopeDim W' μ = if μ < c then endSlopeDim W μ else 0 := by
  obtain ⟨-, hint, hstab⟩ := endSlopes_exact W
  let A := slopeSummand (MonoidHom.id Γc) (endCompletedRep W)
  let U := ⨆ (μ : ℝ) (_ : μ < c), A μ
  let U' := ⨆ (μ : ℝ) (_ : ¬ μ < c), A μ
  have hc : IsCompl U U' := by
    refine ⟨?_, ?_⟩
    · exact hint.submodule_iSupIndep.disjoint_biSup_biSup (s := {μ | μ < c})
        (t := {μ | ¬ μ < c}) (Set.disjoint_left.mpr fun μ h h' => h' h)
    · rw [codisjoint_iff, ← iSup_split A (· < c)]
      exact hint.submodule_iSup_eq_top
  -- stability of the two parts under the whole Galois group of the end field
  have hstabT (P : ℝ → Prop) (τ : Gal(endGenericClosure k/endField k)) :
      ∀ v ∈ ⨆ (μ : ℝ) (_ : P μ), A μ,
        fieldMonodromy ℓ (endField k) (endGenericClosure k) W τ v ∈ ⨆ (μ : ℝ) (_ : P μ), A μ := by
    obtain ⟨σ, rfl⟩ := (henselianCompletionGalois k).bijective.2 τ
    have hle : (⨆ (μ : ℝ) (_ : P μ), A μ) ≤ (⨆ (μ : ℝ) (_ : P μ), A μ).comap
        ((endCompletedRep W).representation σ) :=
      iSup₂_le fun μ hμ w hw => Submodule.mem_comap.2
        ((le_iSup₂_of_le μ hμ le_rfl : A μ ≤ _) (hstab μ σ w hw))
    exact fun v hv => hle hv
  obtain ⟨W', i, p, hip, hi, hrange, -⟩ :=
    exists_fieldLisseRetract ℓ W U U' hc (hstabT (· < c)) (hstabT (fun μ => ¬ μ < c))
  refine ⟨W', i, p, hip, fun μ => ?_⟩
  have hpi (x) : lisseStalkMap ℓ (endField k) (endGenericClosure k) p
      (lisseStalkMap ℓ (endField k) (endGenericClosure k) i x) = x := by
    have := LinearMap.congr_fun (congrArg (lisseStalkMap ℓ (endField k) (endGenericClosure k)) hip) x
    rwa [fieldLisseStalkMap_comp, fieldLisseStalkMap_id] at this
  rw [endSlopeDim_eq_rep, endSlopeDim_eq_rep]
  exact finrank_slopeSummand_of_retract (MonoidHom.id Γc) (endCompletedIntertwining i)
    (endCompletedIntertwining p) hpi c hrange hc.disjoint μ

end Retract

end Langlands.Henniart.Laumon
