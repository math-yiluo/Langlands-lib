import Langlands.Correspondence.Laumon.CompletionChoiceConjugation
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.LocalTermsInputs
import Langlands.Correspondence.Laumon.BoundaryMonodromyProof

/-!
# Independence of the completion choice

`ladicSwan f A` depends on `f` only through the preimages under `f` of wild inertia, of the
groups `G^{μ+}` and of the groups `G^μ` (`ladicSwan_eq_of_comap_eq`). Two completion data at the
same place therefore give the same Swan conductor as soon as their Galois isomorphisms carry
these groups to the same subgroups of the decomposition group (`completionSwan_eq_of_map_eq`).
Combined with the conjugation of completion choices at a point, this reduces the independence
of the completion choice at a closed point of a smooth curve over a finite field to the
comparison of two data at one place (`completionSwan_eq_of_pointCompletionChoice`).
-/

noncomputable section

universe u uK uΩ uK' uΩ' uH uV

open CategoryTheory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)

section Comap

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {K' : Type uK'} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
  {Ω' : Type uΩ'} [Field Ω'] [Algebra K' Ω'] [IsSepClosure K' Ω']
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) (f' : H →* (Ω' ≃ₐ[K'] Ω')) {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- The slope summand of slope `μ` depends on `f` only through the preimages of wild inertia,
of `G^{μ+}` and of `G^μ`. -/
theorem slopeSummand_eq_of_comap_eq (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    (μ : ℝ) (hP : (localWildInertia K Ω).comap f = (localWildInertia K' Ω').comap f')
    (hplus : (upperPlusRamificationGroup K Ω μ).comap f =
      (upperPlusRamificationGroup K' Ω' μ).comap f')
    (hup : (localAbsoluteUpperRamificationGroup K Ω μ).comap f =
      (localAbsoluteUpperRamificationGroup K' Ω' μ).comap f') :
    slopeSummand f A μ = slopeSummand f' A μ := by
  unfold slopeSummand
  rw [hP, hplus, hup]

/-- **The Swan conductor depends only on the ramification subgroups.** `ladicSwan f A` depends
on `f` only through the preimages under `f` of wild inertia and of the groups `G^{μ+}` and
`G^μ`. -/
theorem ladicSwan_eq_of_comap_eq (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    (hP : (localWildInertia K Ω).comap f = (localWildInertia K' Ω').comap f')
    (hplus : ∀ μ, (upperPlusRamificationGroup K Ω μ).comap f =
      (upperPlusRamificationGroup K' Ω' μ).comap f')
    (hup : ∀ μ, (localAbsoluteUpperRamificationGroup K Ω μ).comap f =
      (localAbsoluteUpperRamificationGroup K' Ω' μ).comap f') :
    ladicSwan f A = ladicSwan f' A := by
  unfold ladicSwan
  refine finsum_congr fun μ => ?_
  rw [slopeSummand_eq_of_comap_eq f f' A μ hP (hplus μ) (hup μ)]

end Comap

section Datum

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- **Two completion data at one place.** If the Galois isomorphisms of two completion data at
the same place carry wild inertia, the groups `G^{μ+}` and the groups `G^μ` to the same
subgroups of the decomposition group, the two data give the same Swan conductor. -/
theorem completionSwan_eq_of_map_eq (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    (F : ProEtale.LisseSheaf ℓ U) (D D' : PlaceCompletionDatum C W Q)
    (hP : (localWildInertia (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))).map
        D.φ.toMulEquiv.toMonoidHom =
      (localWildInertia (LaurentSeries D'.κ) (SeparableClosure (LaurentSeries D'.κ))).map
        D'.φ.toMulEquiv.toMonoidHom)
    (hplus : ∀ μ, (upperPlusRamificationGroup (LaurentSeries D.κ)
        (SeparableClosure (LaurentSeries D.κ)) μ).map D.φ.toMulEquiv.toMonoidHom =
      (upperPlusRamificationGroup (LaurentSeries D'.κ)
        (SeparableClosure (LaurentSeries D'.κ)) μ).map D'.φ.toMulEquiv.toMonoidHom)
    (hup : ∀ μ, (localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
        (SeparableClosure (LaurentSeries D.κ)) μ).map D.φ.toMulEquiv.toMonoidHom =
      (localAbsoluteUpperRamificationGroup (LaurentSeries D'.κ)
        (SeparableClosure (LaurentSeries D'.κ)) μ).map D'.φ.toMulEquiv.toMonoidHom) :
    completionSwan U ℓ F D = completionSwan U ℓ F D' := by
  unfold completionSwan
  apply ladicSwan_eq_of_comap_eq
  · rw [Subgroup.comap_equiv_eq_map_symm', Subgroup.comap_equiv_eq_map_symm']
    exact hP
  · intro μ
    rw [Subgroup.comap_equiv_eq_map_symm', Subgroup.comap_equiv_eq_map_symm']
    exact hplus μ
  · intro μ
    rw [Subgroup.comap_equiv_eq_map_symm', Subgroup.comap_equiv_eq_map_symm']
    exact hup μ

end Datum

section Point

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction to one place.** Assume the description of the local monodromy at the places
above a closed point (`BoundaryStalkInertiaStatement`). For a lisse sheaf on a nonempty open of
a smooth curve over a finite field and two completion choices `c` and `c'` at a closed point,
if any two completion data at the place of `c'` give the same Swan conductor, then `c` and `c'`
give the same Swan conductor. -/
theorem completionSwan_eq_of_pointCompletionChoice (hBSI : BoundaryStalkInertiaStatement.{u})
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ringChar k ≠ ℓ)
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U)
    (z : X.left) (hz : z ∈ X.left.finitePoints) (c c' : PointCompletionChoice X.left z)
    (hfix : ∀ D D' : PlaceCompletionDatum X.left c'.W c'.Q,
      completionSwan U ℓ F D = completionSwan U ℓ F D') :
    completionSwan U ℓ F c.datum = completionSwan U ℓ F c'.datum := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 X.hom›
  have hcl : IsClosed ({z} : Set X.left) := by
    have h := X.hom.finitePoints_eq_closedPoints
    rw [h] at hz
    exact hz
  have hℓ0 : (ℓ : k) ≠ 0 := by
    intro h0
    have hp := CharP.char_is_prime k (ringChar k)
    rw [CharP.cast_eq_zero_iff k (ringChar k)] at h0
    exact hℓ ((Nat.prime_dvd_prime_iff_eq hp Fact.out).1 h0)
  have := c.isMaximal
  have := c'.isMaximal
  obtain ⟨hQ, -⟩ := (hBSI k ℓ hℓ0 X.left U F z hcl c.W c.isAffineOpen c.mem).1 c.Q c.comap_eq
  obtain ⟨hQ', -⟩ :=
    (hBSI k ℓ hℓ0 X.left U F z hcl c'.W c'.isAffineOpen c'.mem).1 c'.Q c'.comap_eq
  have : IsDedekindDomain Γ(X.left, c.W) :=
    isDedekindDomain_of_smoothOfRelativeDimension_one X c.isAffineOpen
  obtain ⟨D, hD⟩ := c.exists_datum_completionSwan_eq c'
    (primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one X hz c.isAffineOpen c.mem) U ℓ F hQ hQ'
  rw [← hD]
  exact hfix D c'.datum

set_option synthInstance.maxHeartbeats 400000 in
/-- **Independence of the completion choice, from the comparison at one place.** Assume
`BoundaryStalkInertiaStatement`, and that two completion data at a place `Q` of a Dedekind affine
chart, where `Q` contains a nonzero element of the ring of sections, give the same Swan
conductor. Then `CompletionSwanIndependenceStatement` holds. -/
theorem completionSwanIndependence_of_comparison (hBSI : BoundaryStalkInertiaStatement.{u})
    (hcmp : ∀ (C : Scheme.{u}) [IsIntegral C] (W : C.Opens) [Nonempty W]
      (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
      [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime]
      (r : Γ(C, W)), r ≠ 0 →
      algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q →
      ∀ (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime] (F : ProEtale.LisseSheaf ℓ U)
        (D D' : PlaceCompletionDatum C W Q), completionSwan U ℓ F D = completionSwan U ℓ F D') :
    CompletionSwanIndependenceStatement.{u} := by
  intro k _ _ ℓ _ hℓ X _ _ _ _ _ U _ F z hz c c'
  refine completionSwan_eq_of_pointCompletionChoice hBSI k ℓ hℓ.out X U F z hz c c' ?_
  intro D D'
  have : IsDedekindDomain Γ(X.left, c'.W) :=
    isDedekindDomain_of_smoothOfRelativeDimension_one X c'.isAffineOpen
  have := functionField_isFractionRing_of_isAffineOpen X.left c'.W c'.isAffineOpen
  have := c'.isMaximal
  obtain ⟨r, hrp, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one X hz c'.isAffineOpen c'.mem)
  have hrQ : algebraMap Γ(X.left, c'.W) (integralClosure Γ(X.left, c'.W)
      (SeparableClosure X.left.functionField)) r ∈ c'.Q := by
    rw [← Ideal.mem_comap, c'.comap_eq]
    exact hrp
  exact hcmp X.left c'.W c'.Q r hr hrQ U ℓ F D D'

set_option synthInstance.maxHeartbeats 400000 in
/-- **Independence of the completion choice** (Laumon (2.2.1)), assuming the description of the
local monodromy at the places above a closed point (`BoundaryStalkInertiaStatement`). -/
theorem completionSwanIndependence_of_boundaryStalkInertia
    (hBSI : BoundaryStalkInertiaStatement.{u}) : CompletionSwanIndependenceStatement.{u} := by
  refine completionSwanIndependence_of_comparison hBSI ?_
  intro C _ W _ Q _ _ _ r hr hrQ U _ ℓ _ F D D'
  exact completionSwan_eq_of_map_eq U ℓ F D D'
    (PlaceCompletionDatum.map_localWildInertia_eq D D' hr hrQ)
    (fun μ => PlaceCompletionDatum.map_closure_iSup_localAbsoluteUpperRamificationGroup_eq D D'
      hr hrQ (fun v => μ < v))
    (fun μ => PlaceCompletionDatum.map_localAbsoluteUpperRamificationGroup_eq D D' hr hrQ μ)

/-- **Independence of the completion choice** (`CompletionSwanIndependenceStatement`;
Laumon (2.2.1)). -/
theorem completionSwanIndependence : CompletionSwanIndependenceStatement.{u} :=
  completionSwanIndependence_of_boundaryStalkInertia boundaryStalkInertia

end Point

end Langlands.Henniart.Laumon
