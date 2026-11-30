import Langlands.Correspondence.Laumon.LocalTermsInputs
import Langlands.Correspondence.Laumon.BoundaryMonodromyProof
import Langlands.Correspondence.Laumon.CompletionWildInertia
import Langlands.Correspondence.Laumon.SlopeSummandTwist

noncomputable section

universe u uK uΩ uH uV

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.LocalGalois.SepClosed (absoluteInertia)

section Swan

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- A representation on which wild inertia acts trivially has Swan conductor zero: every slope
summand of positive slope vanishes. -/
theorem ladicSwan_eq_zero_of_wildInertia (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    (hA : ∀ h : H, f h ∈ localWildInertia K Ω → A.representation h = 1) :
    ladicSwan f A = 0 := by
  unfold ladicSwan
  apply finsum_eq_zero_of_forall_eq_zero
  intro μ
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · rw [slopeSummand_of_neg f A hμ, finrank_bot, Nat.cast_zero, mul_zero]
  · rw [zero_mul]
  · have hbot : slopeSummand f A μ = ⊥ := by
      refine eq_bot_iff.mpr ((slopeSummand_le_ker f A hμ).trans ?_)
      rw [Representation.Coinvariants.ker, Submodule.span_le]
      rintro _ ⟨⟨g, v⟩, rfl⟩
      have h1 := hA g
        (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia
          K Ω hμ g.2)
      simp [h1]
    rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

end Swan

section Datum

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- The isomorphism of a completion datum carries the absolute inertia of `κ((t))` into the
inertia group of the place `Q`. -/
theorem PlaceCompletionDatum.restrictScalars_mem_inertia (D : PlaceCompletionDatum C W Q)
    {σ : Gal(SeparableClosure (LaurentSeries D.κ)/LaurentSeries D.κ)}
    (hσ : σ ∈ absoluteInertia (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))) :
    AlgEquiv.restrictScalarsHom C.functionField (D.φ σ) ∈
      Q.inertia Gal(SeparableClosure C.functionField/C.functionField) := by
  rw [Ideal.mem_inertia]
  intro b
  rw [(D.integral _).2]
  have h1 : ((AlgEquiv.restrictScalarsHom C.functionField (D.φ σ) • b :
      integralClosure Γ(C, W) (SeparableClosure C.functionField)) :
        SeparableClosure C.functionField) = D.φ σ b := rfl
  rw [Subalgebra.coe_sub, map_sub, h1, D.ι_φ]
  exact sub_lt_one_of_mem_absoluteInertia D.κ hσ (D.integral b).1

end Datum

section Residue

attribute [local instance] Ideal.Quotient.field

/-- The kernel of `R → (B/Q)^alg` is the contraction of the maximal ideal `Q` of `B`. -/
theorem ker_algebraMap_algebraicClosure_quotient {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (Q : Ideal B) [Q.IsMaximal] :
    RingHom.ker (algebraMap R (AlgebraicClosure (B ⧸ Q))) = Q.comap (algebraMap R B) := by
  ext a
  have key : algebraMap R (AlgebraicClosure (B ⧸ Q)) a =
      algebraMap (B ⧸ Q) (AlgebraicClosure (B ⧸ Q)) (Ideal.Quotient.mk Q (algebraMap R B a)) :=
    rfl
  rw [RingHom.mem_ker, Ideal.mem_comap, key, map_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]

end Residue

section Geometric

attribute [local instance] Ideal.Quotient.field

variable (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
  (W : C.Opens) [Nonempty W] (hW : IsAffineOpen W)
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]

set_option synthInstance.maxHeartbeats 400000 in
/-- The geometric point over a place `Q` above `z` lies over `z`. -/
theorem placeGeometricPoint_apply (z : C) (hzW : z ∈ W)
    (hQ : Q.comap (algebraMap Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal)
    (x : Spec (.of (AlgebraicClosure
      (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q)))) :
    placeGeometricPoint C W hW Q x = z := by
  have hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(C, W) (AlgebraicClosure
      (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q)))) x =
        hW.primeIdealOf ⟨z, hzW⟩ := by
    apply PrimeSpectrum.ext
    change Ideal.comap _ x.asIdeal = _
    have := x.isPrime
    rw [← hQ, Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot]
    exact ker_algebraMap_algebraicClosure_quotient Q
  change hW.fromSpec (Spec.map _ x) = z
  rw [hx, hW.fromSpec_primeIdealOf]

/-- For `z ∈ U`, the geometric point over a place `Q` above `z` factors through `U`. -/
def placeGeometricPointLift (z : C) (hzW : z ∈ W) (hzU : z ∈ U)
    (hQ : Q.comap (algebraMap Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal) :
    Spec (.of (AlgebraicClosure
      (integralClosure Γ(C, W) (SeparableClosure C.functionField) ⧸ Q))) ⟶ U :=
  IsOpenImmersion.lift U.ι (placeGeometricPoint C W hW Q) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, placeGeometricPoint_apply C W hW Q z hzW hQ x]
    exact hzU)

omit [Nonempty U] in
/-- For `z ∈ U`, the stalk of `j_* F` at the geometric point over a place `Q` above `z` is the
stalk of `F` at the lifted geometric point of `U`. -/
theorem finrank_placeDirectImageStalk (F : ProEtale.LisseSheaf ℓ U) (z : C) (hzW : z ∈ W)
    (hzU : z ∈ U)
    (hQ : Q.comap (algebraMap Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal) :
    Module.finrank (PadicAlgCl ℓ) (placeDirectImageStalk C U ℓ W hW Q F) =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ (placeGeometricPointLift C U W hW Q z hzW hzU hQ)).obj
          F.obj)) := by
  set p' := placeGeometricPointLift C U W hW Q z hzW hzU hQ
  have hp : p' ≫ U.ι = placeGeometricPoint C W hW Q := IsOpenImmersion.lift_fac _ _ _
  let e1 : (geometricStalkFunctor ℓ (placeGeometricPoint C W hW Q)).obj
      ((U.ι)_*ᵃ[ℓ].obj F.obj) ≅
        (geometricStalkFunctor ℓ p').obj ((U.ι)^*ᵃ[ℓ].obj ((U.ι)_*ᵃ[ℓ].obj F.obj)) :=
    (AdicSheaf.forget _ ⋙ Sheaf.Γ _ _).mapIso
      ((adicUpperStarCongr ℓ hp.symm).app _ ≪≫ (adicUpperStarComp ℓ p' U.ι).app _)
  let e2 : (geometricStalkFunctor ℓ p').obj ((U.ι)^*ᵃ[ℓ].obj ((U.ι)_*ᵃ[ℓ].obj F.obj)) ≅
      (geometricStalkFunctor ℓ p').obj F.obj :=
    (geometricStalkFunctor ℓ p').mapIso
      (asIso ((adicUpperStarLowerStarAdjunction ℓ U.ι).counit.app F.obj))
  exact ((WeilCoefficients.toModuleCat ℓ).mapIso (e1 ≪≫ e2)).toLinearEquiv.finrank_eq

/-- The generic monodromy of a lisse sheaf `F` on `U` has the dimension of the stalk of `F` at
the geometric point `Spec (AlgebraicClosure Ω) → Spec Ω → Spec K(C) → U`, where
`Ω = K(C)^sep` (`fieldGeometricPoint` followed by `curveGenericPoint`). -/
theorem finrank_genericMonodromy (F : ProEtale.LisseSheaf ℓ U) :
    Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ F) =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ (fieldGeometricPoint C.functionField
          (SeparableClosure C.functionField) ≫ curveGenericPoint C U)).obj F.obj)) := by
  let e : (geometricStalkFunctor ℓ (fieldGeometricPoint C.functionField
      (SeparableClosure C.functionField) ≫ curveGenericPoint C U)).obj F.obj ≅
        (geometricStalkFunctor ℓ (fieldGeometricPoint C.functionField
          (SeparableClosure C.functionField))).obj ((curveGenericPoint C U)^*ᵃ[ℓ].obj F.obj) :=
    (AdicSheaf.forget _ ⋙ Sheaf.Γ _ _).mapIso ((adicUpperStarComp ℓ _ _).app F.obj)
  exact ((WeilCoefficients.toModuleCat ℓ).mapIso e).toLinearEquiv.finrank_eq.symm

/-- For `z ∈ U`, the stalk of `j_* F` at the geometric point over a place above `z` has the
dimension of the generic stalk. -/
theorem finrank_placeDirectImageStalk_eq (F : ProEtale.LisseSheaf ℓ U) (z : C) (hzW : z ∈ W)
    (hzU : z ∈ U)
    (hQ : Q.comap (algebraMap Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal) :
    Module.finrank (PadicAlgCl ℓ) (placeDirectImageStalk C U ℓ W hW Q F) =
      Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ F) := by
  rw [finrank_placeDirectImageStalk C U ℓ W hW Q F z hzW hzU hQ, finrank_genericMonodromy]
  exact F.property.finrank_geometricStalkFunctor_eq _ _

/-- If a lisse sheaf `F` on `U` is lisse at a closed point `z ∈ U`, the inertia group of every
place `Q` above `z` acts trivially on the generic monodromy of `F`: the stalk of `j_* F` at the
geometric point over `Q` is the space of inertia invariants and has the generic dimension. -/
theorem genericMonodromy_eq_one_of_mem_inertia (hBSI : BoundaryStalkInertiaStatement.{u})
    (k : Type u) [Field k] [Finite k] (hℓ : (ℓ : k) ≠ 0) [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] (F : ProEtale.LisseSheaf ℓ U) (z : C)
    (hz : IsClosed ({z} : Set C)) (hzW : z ∈ W) (hzU : z ∈ U)
    (hQ : Q.comap (algebraMap Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal)
    {σ : Gal(SeparableClosure C.functionField/C.functionField)}
    (hσ : σ ∈ Q.inertia Gal(SeparableClosure C.functionField/C.functionField)) :
    (genericMonodromy C U ℓ F).representation σ = 1 := by
  obtain ⟨-, f, hf, -⟩ := hBSI k ℓ hℓ C U F z hz W hW hzW
  obtain ⟨hinj, hrange⟩ := hf Q hQ
  have : Module.Finite (PadicAlgCl ℓ) (placeDirectImageStalk C U ℓ W hW Q F) :=
    Module.Finite.of_injective (f Q hQ) hinj
  have hsurj : Function.Surjective (f Q hQ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_placeDirectImageStalk_eq C U ℓ W hW Q F z hzW hzU hQ)).1 hinj
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := hsurj v
  rw [Module.End.one_apply]
  exact (hrange _).1 ⟨w, rfl⟩ σ hσ

end Geometric

section Unramified

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- If every element of the decomposition group whose restriction lies in the inertia group of
`Q` acts trivially on the local monodromy, then its Swan conductor vanishes for every completion
datum at `Q`. -/
theorem completionSwan_eq_zero_of_inertia (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    (F : ProEtale.LisseSheaf ℓ U) (D : PlaceCompletionDatum C W Q)
    (h : ∀ g : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q),
      AlgEquiv.restrictScalarsHom C.functionField g ∈
          Q.inertia Gal(SeparableClosure C.functionField/C.functionField) →
        (boundaryMonodromy C U ℓ W F Q).representation g = 1) :
    completionSwan U ℓ F D = 0 := by
  unfold completionSwan
  apply ladicSwan_eq_zero_of_wildInertia
  intro g hg
  apply h
  have hI := D.restrictScalars_mem_inertia (localWildInertia_le_absoluteInertia _ _ hg)
  rwa [show D.φ (D.φ.symm.toMulEquiv.toMonoidHom g) = g from D.φ.apply_symm_apply g] at hI

/-- If `A` is equivalent to the restriction of `B` along `φ`, an element `g` acts trivially on
`A` as soon as `φ g` acts trivially on `B`. -/
theorem _root_.Langlands.FiniteRepresentation.representation_eq_one_of_equiv_restrict
    {K : Type*} [Field K] {G H : Type*} [Monoid G] [Monoid H] {φ : H →* G}
    {A : FiniteRepresentation.{_, _, uV} K H} {B : FiniteRepresentation.{_, _, uV} K G}
    (e : FiniteRepresentation.Equiv A (FiniteRepresentation.restrict φ B)) {g : H}
    (hg : B.representation (φ g) = 1) : A.representation g = 1 := by
  apply LinearMap.ext
  intro v
  apply e.toLinearEquiv.injective
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  change _ = B.representation (φ g) _ at h1
  rw [hg] at h1
  exact h1

end Unramified

section Statement

/-- The prime `ℓ` is invertible in a finite field `k` of characteristic different from `ℓ`. -/
theorem natCast_ne_zero_of_ringChar_ne (k : Type*) [Field k] [Finite k] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h : ringChar k ≠ ℓ) : (ℓ : k) ≠ 0 := by
  intro h0
  have hp := CharP.char_is_prime k (ringChar k)
  rw [CharP.cast_eq_zero_iff k (ringChar k)] at h0
  exact h ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 h0)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor vanishes where the sheaf is lisse**, assuming the description of the
stalks of `j_* F` at the places above a closed point (`BoundaryStalkInertiaStatement`). -/
theorem unramifiedCompletionSwan_of_boundaryStalkInertia
    (hBSI : BoundaryStalkInertiaStatement.{u}) : UnramifiedCompletionSwanStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ U _ F z hz hzU c
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 X.hom›
  have hcl : IsClosed ({z} : Set X.left) := by
    have h := X.hom.finitePoints_eq_closedPoints
    rw [h] at hz
    exact hz
  have hℓ : (ℓ : k) ≠ 0 := natCast_ne_zero_of_ringChar_ne k Fact.out Fact.out
  have := c.isMaximal
  obtain ⟨⟨e⟩, -⟩ := (hBSI k ℓ hℓ X.left U F z hcl c.W c.isAffineOpen c.mem).1 c.Q c.comap_eq
  refine completionSwan_eq_zero_of_inertia U ℓ F c.datum fun g hg => ?_
  exact FiniteRepresentation.representation_eq_one_of_equiv_restrict e
    (genericMonodromy_eq_one_of_mem_inertia X.left U ℓ c.W c.isAffineOpen c.Q hBSI k
      hℓ F z hcl c.mem hzU c.comap_eq hg)

/-- **The Swan conductor vanishes where the sheaf is lisse** (`UnramifiedCompletionSwanStatement`;
Laumon (2.1.4)–(2.1.5)). -/
theorem unramifiedCompletionSwan : UnramifiedCompletionSwanStatement.{u} :=
  unramifiedCompletionSwan_of_boundaryStalkInertia boundaryStalkInertia

end Statement

end Langlands.Henniart.Laumon
