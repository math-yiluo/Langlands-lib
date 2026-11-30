import Langlands.Correspondence.Laumon.LocalTermsSwan
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Transport of completion data along the Galois group

For a place `Q` above a closed point of an integral scheme `C` and an automorphism `τ` of the
separable closure of `K(C)` carrying the decomposition field of `Q` onto that of a place `Q'`, a
completion datum at `Q` transports to a completion datum at `Q'`: the same Laurent series field,
the embedding precomposed with `τ⁻¹` and the Galois isomorphism followed by conjugation by `τ`.
If the local monodromies at `Q` and `Q'` are restrictions of the generic monodromy, the two data
give the same Swan conductor (`completionSwan_transport`).
-/

noncomputable section

universe u uH uH' uV

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia
  semilinearAutCongr semilinearRestrict semilinearGaloisHomeomorph)

section Surjective

variable {k : Type*} [CommRing k] {G H : Type*} [Group G] [Group H] {V : Type*}
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) {f : H →* G}

/-- Restriction along a surjective homomorphism does not change the invariants. -/
theorem invariants_comp_of_surjective (hf : Function.Surjective f) :
    Representation.invariants (ρ.comp f) = Representation.invariants ρ := by
  ext v
  simp only [Representation.mem_invariants, MonoidHom.coe_comp, Function.comp_apply]
  refine ⟨fun h g => ?_, fun h h' => h (f h')⟩
  obtain ⟨h', rfl⟩ := hf g
  exact h h'

/-- Restriction along a surjective homomorphism does not change the coinvariant kernel. -/
theorem coinvariantsKer_comp_of_surjective (hf : Function.Surjective f) :
    Representation.Coinvariants.ker (ρ.comp f) = Representation.Coinvariants.ker ρ := by
  rw [Representation.Coinvariants.ker, Representation.Coinvariants.ker]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨h, w⟩, rfl⟩
    exact ⟨(f h, w), rfl⟩
  · rintro ⟨⟨g, w⟩, rfl⟩
    obtain ⟨h, rfl⟩ := hf g
    exact ⟨(h, w), rfl⟩

end Surjective

section Subgroup

variable {k : Type*} [CommRing k] {G H : Type*} [Group G] [Group H] {V : Type*}
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) {e : H →* G}
  (he : Function.Surjective e) (S : Subgroup G)

include he in
/-- The vectors fixed by the preimage of `S` under a surjection `e`, for the action through `e`,
are the vectors fixed by `S`. -/
theorem fixedVectors_comp_comap : fixedVectors (ρ.comp e) (S.comap e) = fixedVectors ρ S := by
  unfold fixedVectors
  have h : (ρ.comp e).comp (S.comap e).subtype = (ρ.comp S.subtype).comp (e.subgroupComap S) :=
    rfl
  rw [h, invariants_comp_of_surjective _ (e.subgroupComap_surjective S he)]

include he in
/-- The coinvariant kernel of the preimage of `S` under a surjection `e`, for the action through
`e`, is the coinvariant kernel of `S`. -/
theorem coinvariantsKer_comp_comap :
    Representation.Coinvariants.ker ((ρ.comp e).comp (S.comap e).subtype) =
      Representation.Coinvariants.ker (ρ.comp S.subtype) := by
  have h : (ρ.comp e).comp (S.comap e).subtype = (ρ.comp S.subtype).comp (e.subgroupComap S) :=
    rfl
  rw [h, coinvariantsKer_comp_of_surjective _ (e.subgroupComap_surjective S he)]

end Subgroup

section Conjugation

/-- If `f₂ ∘ f₁` is the conjugate of `f` by `g`, the action of `g` is an equivalence from the
restriction of `B` along `f` to its restriction along `f₁` then `f₂`. -/
def _root_.Langlands.FiniteRepresentation.restrictConjEquiv {K : Type*} [Field K]
    {G H H₁ : Type*} [Group G] [Monoid H] [Monoid H₁] (B : FiniteRepresentation.{_, _, uV} K G)
    {f : H →* G} {f₁ : H →* H₁} {f₂ : H₁ →* G} (g : G)
    (h : ∀ x, f₂ (f₁ x) = g * f x * g⁻¹) :
    FiniteRepresentation.Equiv (FiniteRepresentation.restrict f B)
      (FiniteRepresentation.restrict f₁ (FiniteRepresentation.restrict f₂ B)) :=
  have hinv : ∀ v, B.representation g⁻¹ (B.representation g v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinv' : ∀ v, B.representation g (B.representation g⁻¹ v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  Representation.Equiv.mk
    { toLinearMap := B.representation g
      invFun := B.representation g⁻¹
      left_inv := hinv
      right_inv := hinv' }
    (fun x => by
      apply LinearMap.ext
      intro v
      change B.representation g (B.representation (f x) v) =
        B.representation (f₂ (f₁ x)) (B.representation g v)
      rw [h, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg (fun w : B.obj => B.representation g (B.representation (f x) w))
        (hinv v).symm)

end Conjugation

section Slopes

open ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] {H' : Type uH'} [Group H'] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- The slope summands of a representation are unchanged by restriction along a group
isomorphism `e`, when the groups act through `f ∘ e`. -/
theorem slopeSummand_comp_mulEquiv (e : H' ≃* H)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (μ : ℝ) :
    slopeSummand (f.comp e.toMonoidHom) (A.restrict e.toMonoidHom) μ = slopeSummand f A μ := by
  unfold slopeSummand
  simp only [← Subgroup.comap_comap]
  split_ifs
  · exact fixedVectors_comp_comap A.representation (e := e.toMonoidHom) e.surjective _
  · rw [← fixedVectors_comp_comap A.representation (e := e.toMonoidHom) e.surjective _,
      ← coinvariantsKer_comp_comap A.representation (e := e.toMonoidHom) e.surjective _]
    rfl
  · rfl

/-- Laumon's Swan conductor `s(V)` is unchanged by restriction along a group isomorphism `e`,
when the groups act through `f ∘ e`. -/
theorem ladicSwan_comp_mulEquiv (e : H' ≃* H)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) :
    ladicSwan (f.comp e.toMonoidHom) (A.restrict e.toMonoidHom) = ladicSwan f A := by
  unfold ladicSwan
  congr 1
  funext μ
  rw [slopeSummand_comp_mulEquiv]
  rfl

end Slopes

section Datum

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Langlands.LocalGalois.SepClosed (closureValuation)

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
  {W' : C.Opens} [Nonempty W']
  {Q' : Ideal (integralClosure Γ(C, W') (SeparableClosure C.functionField))}

/-- Conjugation by an automorphism `τ` of the separable closure of `K(C)` that carries the
decomposition field of `Q` onto that of `Q'`, as a topological isomorphism of the decomposition
groups. -/
def decompositionConj (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q) :
    Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) ≃ₜ*
      Gal(SeparableClosure C.functionField/placeDecompositionField C W' Q') :=
  let τ₀ := semilinearRestrict τ.toRingEquiv hτ
  let c := semilinearAutCongr τ₀ τ.toRingEquiv (fun _ => rfl)
  have hc : ∀ σ x, c σ (τ.toRingEquiv x) = τ.toRingEquiv (σ x) := fun σ x => by
    change τ (σ (τ.symm (τ x))) = τ (σ x)
    rw [AlgEquiv.symm_apply_apply]
  { c with
    continuous_toFun :=
      (semilinearGaloisHomeomorph τ₀ τ.toRingEquiv (fun _ => rfl) c hc).continuous_toFun
    continuous_invFun :=
      (semilinearGaloisHomeomorph τ₀ τ.toRingEquiv (fun _ => rfl) c hc).continuous_invFun }

@[simp]
theorem decompositionConj_apply (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q)
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (x : SeparableClosure C.functionField) :
    decompositionConj τ hτ σ x = τ (σ (τ.symm x)) :=
  rfl

@[simp]
theorem decompositionConj_symm_apply (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q)
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W' Q'))
    (x : SeparableClosure C.functionField) :
    (decompositionConj τ hτ).symm σ x = τ.symm (σ (τ x)) :=
  rfl

/-- **Transport of a completion datum.** Let `D` be a completion datum at `Q` and `τ` an
automorphism of `K(C)^sep` carrying the decomposition field of `Q` onto that of `Q'`, such that
`v ∘ D.ι ∘ τ⁻¹` is at most one on the integral closure at `Q'` and less than one exactly on `Q'`.
Then `D.ι ∘ τ⁻¹`, with `D.φ` followed by conjugation by `τ`, is a completion datum at `Q'`. -/
def PlaceCompletionDatum.transport (D : PlaceCompletionDatum C W Q)
    (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q)
    (hint : ∀ b : integralClosure Γ(C, W') (SeparableClosure C.functionField),
      closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) ≤ 1 ∧
        (b ∈ Q' ↔ closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) < 1)) :
    PlaceCompletionDatum C W' Q' where
  κ := D.κ
  ι₀ := D.ι₀.comp (semilinearRestrict τ.toRingEquiv hτ).symm.toRingHom
  ι := D.ι.comp τ.symm.toRingEquiv.toRingHom
  φ := D.φ.trans (decompositionConj τ hτ)
  denseRange := by
    have h : Set.range (D.ι₀.comp (semilinearRestrict τ.toRingEquiv hτ).symm.toRingHom) =
        Set.range D.ι₀ :=
      (semilinearRestrict τ.toRingEquiv hτ).symm.surjective.range_comp _
    show Dense (Set.range _)
    rw [h]
    exact D.denseRange
  ι_eq a := D.ι_eq ((semilinearRestrict τ.toRingEquiv hτ).symm a)
  ι_φ σ a := by
    have h1 : (D.φ.trans (decompositionConj τ hτ)) σ a = τ (D.φ σ (τ.symm a)) := rfl
    show D.ι (τ.symm ((D.φ.trans (decompositionConj τ hτ)) σ a)) = σ (D.ι (τ.symm a))
    rw [h1, AlgEquiv.symm_apply_apply]
    exact D.ι_φ σ (τ.symm a)
  integral := hint

/-- **The Swan conductor of a transported datum.** If the local monodromies at `Q` and `Q'` are
the restrictions of the generic monodromy to the decomposition groups, the transport of a
completion datum along `τ` has the same Swan conductor. -/
theorem completionSwan_transport (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    (F : ProEtale.LisseSheaf ℓ U) (D : PlaceCompletionDatum C W Q)
    (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hτ : ∀ x, τ x ∈ placeDecompositionField C W' Q' ↔ x ∈ placeDecompositionField C W Q)
    (hint : ∀ b : integralClosure Γ(C, W') (SeparableClosure C.functionField),
      closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) ≤ 1 ∧
        (b ∈ Q' ↔ closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))
          (D.ι (τ.symm b)) < 1))
    (hQ : Nonempty (FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ W F Q)
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F))))
    (hQ' : Nonempty (FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ W' F Q')
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom C.functionField)
        (genericMonodromy C U ℓ F)))) :
    completionSwan U ℓ F (D.transport τ hτ hint) = completionSwan U ℓ F D := by
  obtain ⟨e⟩ := hQ
  obtain ⟨e'⟩ := hQ'
  have hconj : ∀ σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W' Q'),
      AlgEquiv.restrictScalarsHom C.functionField
          ((decompositionConj τ hτ).symm.toMulEquiv.toMonoidHom σ) =
        τ⁻¹ * AlgEquiv.restrictScalarsHom C.functionField σ * τ⁻¹⁻¹ := by
    intro σ
    ext x
    rw [inv_inv]
    rfl
  change ladicSwan (D.φ.symm.toMulEquiv.toMonoidHom.comp
      (decompositionConj τ hτ).symm.toMulEquiv.toMonoidHom) (boundaryMonodromy C U ℓ W' F Q') =
    ladicSwan D.φ.symm.toMulEquiv.toMonoidHom (boundaryMonodromy C U ℓ W F Q)
  refine (ladicSwan_eq_of_equiv _ e').trans ?_
  refine (ladicSwan_eq_of_equiv _
    (FiniteRepresentation.restrictConjEquiv (genericMonodromy C U ℓ F) τ⁻¹ hconj)).trans ?_
  refine (ladicSwan_comp_mulEquiv _ (decompositionConj τ hτ).symm.toMulEquiv _).trans ?_
  exact (ladicSwan_eq_of_equiv _ e).symm

end Datum

end Langlands.Henniart.Laumon
