import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueTransfer

/-! # The standard module as the finite dual of the Levi dual quotient -/

noncomputable section

open scoped MonoidAlgebra TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealLanglandsDominance

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealLeviDuality RealPrincipalSeriesDuality
  RealStrictCharacterLanglandsQuotient RealReverseTransfer PartialJacquet

private def zPair (n : ℕ) (ds : List RealBlock) :
    Zq n ds →ₗ[ℂ] Module.Dual ℂ (StdSpace n ds) :=
  (nullSpace n ds).liftQ (pairDual ds) fun _ hu =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun h => mem_nullSpace.mp hu h h.2)

private def stdPair (n : ℕ) (ds : List RealBlock) :
    StdSpace n ds →ₗ[ℂ] Module.Dual ℂ (Zq n ds) :=
  (zPair n ds).flip

private theorem stdPair_mk (n : ℕ) (ds : List RealBlock) (h : StdSpace n ds)
    (u : DualSpace n ds) : stdPair n ds h (Submodule.Quotient.mk u) = pairDual ds u h :=
  rfl

private theorem zPair_separates (n : ℕ) (ds : List RealBlock) (z : Zq n ds)
    (hz : ∀ h, stdPair n ds h z = 0) : z = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (nullSpace n ds) z
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_nullSpace.mpr fun h hh => hz ⟨h, hh⟩

private theorem stdPair_injective (n : ℕ) (ds : List RealBlock) :
    Function.Injective (stdPair n ds) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  by_contra hne
  have hne' : (h : Langlands.GeneralLinear n ℝ → ℂ) ≠ 0 := fun he => hne (Subtype.ext he)
  obtain ⟨u, hu, hsep⟩ := exists_integral_mul_ne_zero (isSignedPower ds)
    (mem_kFiniteFunctions_principalSeries h.2) hne'
  exact hsep (LinearMap.congr_fun (LinearMap.mem_ker.mp hh) ((nullSpace n ds).mkQ ⟨u, hu⟩))

private theorem stdPair_equivariant (n : ℕ) (ds : List RealBlock)
    (k : Matrix.unitaryGroup (Fin n) ℝ) (h : StdSpace n ds) :
    stdPair n ds (realStandardRep n ds k h) = (zRep n ds).dual k (stdPair n ds h) := by
  apply LinearMap.ext
  intro z
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (nullSpace n ds) z
  rw [KFiniteDual.dual_apply_apply, zRep_mk, stdPair_mk, stdPair_mk]
  simpa only [KFiniteDual.dual_inv_apply_apply] using
    (LinearMap.congr_fun (pairDual_equivariant ds k⁻¹ u) h).symm

private theorem stdPair_lie (n : ℕ) (ds : List RealBlock)
    (Y : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) (h : StdSpace n ds) (z : Zq n ds) :
    stdPair n ds (realStandardLie n ds Y h) z = -stdPair n ds h (zLie n ds Y z) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (nullSpace n ds) z
  rw [zLie_mk, stdPair_mk, stdPair_mk]
  simpa only [neg_neg] using (congrArg Neg.neg (pairDual_lie ds Y u h)).symm

private theorem stdPair_finite (n : ℕ) (ds : List RealBlock) (h : StdSpace n ds) :
    FiniteVectors.IsFiniteVector (zRep n ds).dual (stdPair n ds h) :=
  isFiniteVector_dual_of_equivariant (stdPair n ds) (stdPair_equivariant n ds)
    ((isRealGKModule_realStandardModule n ds).1 h)

private def stdPairEquiv (n : ℕ) (ds : List RealBlock) :
    StdSpace n ds ≃ₗ[ℂ] (FiniteVectors.subrepresentation (zRep n ds).dual).toSubmodule := by
  let ρ := zRep n ds
  have hfin (z : Zq n ds) : FiniteVectors.IsFiniteVector ρ z := by
    obtain ⟨F, hz, hF, hstable⟩ := quotient_finite _ _ (nullSpace_le_comap_rep n ds)
      (fun v => kFiniteRep_isFiniteVector _ _ v) z
    let : FiniteDimensional ℂ F := hF
    refine Submodule.finiteDimensional_of_le (S₂ := F) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact hstable k z hz
  have hcont (z : Zq n ds) (ℓ : Module.Dual ℂ (Zq n ds)) :
      Continuous fun k => ℓ (ρ k z) :=
    quotient_continuous _ _ (nullSpace_le_comap_rep n ds)
      (fun v ℓ => kFiniteRep_continuous (principalSeries ℝ n (dualChar (realPositionCharacter ds)))
        (fun _ hf => hf.1) _ v ℓ) z ℓ
  letI : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin n) ℝ] ρ.asModule :=
    KFiniteDual.isSemisimpleModule hfin hcont
  have hblock := KFiniteDual.finiteDimensional_block hfin hcont (admissible_z n ds)
  let W : Subrepresentation ρ.dual :=
    { toSubmodule := LinearMap.range (stdPair n ds)
      apply_mem_toSubmodule := by
        rintro k _ ⟨h, rfl⟩
        exact ⟨_, stdPair_equivariant n ds k h⟩ }
  have hW : ∀ ℓ ∈ W, FiniteVectors.IsFiniteVector ρ.dual ℓ := by
    rintro _ ⟨h, rfl⟩
    exact stdPair_finite n ds h
  have hsep : ∀ z : Zq n ds, (∀ ℓ ∈ W, ℓ z = 0) → z = 0 :=
    fun z hz => zPair_separates n ds z fun h => hz _ ⟨h, rfl⟩
  refine LinearEquiv.ofBijective ((stdPair n ds).codRestrict _ (stdPair_finite n ds)) ⟨?_, ?_⟩
  · intro h h' he
    exact stdPair_injective n ds (congrArg Subtype.val he)
  · intro ℓ
    obtain ⟨h, hh⟩ := KFiniteDual.mem_of_separating hblock W hW hsep ℓ.2
    exact ⟨h, Subtype.ext hh⟩

variable {n : ℕ} {ds es : List RealBlock}

private theorem finite_dualMap (e : Zq n ds ≃ₗ[ℂ] Zq n es)
    (hK : ∀ k z, e (zRep n ds k z) = zRep n es k (e z))
    {ℓ : Module.Dual ℂ (Zq n es)} (hℓ : FiniteVectors.IsFiniteVector (zRep n es).dual ℓ) :
    FiniteVectors.IsFiniteVector (zRep n ds).dual (e.dualMap ℓ) := by
  refine isFiniteVector_dual_of_equivariant e.toLinearMap.dualMap (fun k a => LinearMap.ext ?_) hℓ
  intro z
  change a (zRep n es k⁻¹ (e z)) = a (e (zRep n ds k⁻¹ z))
  rw [hK]

/-- Equivariantly equivalent Levi dual quotients have equivariantly equivalent
standard modules, by transposition on the compact-finite duals. -/
theorem standardEquiv_of_zEquiv (e : Zq n ds ≃ₗ[ℂ] Zq n es)
    (hK : ∀ k z, e (zRep n ds k z) = zRep n es k (e z))
    (hLie : ∀ Y z, e (zLie n ds Y z) = zLie n es Y (e z)) :
    ∃ f : StdSpace n ds ≃ₗ[ℂ] StdSpace n es,
      (∀ k h, f (realStandardRep n ds k h) = realStandardRep n es k (f h)) ∧
      ∀ Y h, f (realStandardLie n ds Y h) = realStandardLie n es Y (f h) := by
  have hKs (k) (z) : e.symm (zRep n es k z) = zRep n ds k (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, hK, e.apply_symm_apply]
  have hLies (Y) (z) : e.symm (zLie n es Y z) = zLie n ds Y (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply, hLie, e.apply_symm_apply]
  let D := (FiniteVectors.subrepresentation (zRep n ds).dual).toSubmodule
  let E := (FiniteVectors.subrepresentation (zRep n es).dual).toSubmodule
  let g : D ≃ₗ[ℂ] E := e.symm.dualMap.ofSubmodules D E (by
    apply le_antisymm
    · rintro _ ⟨ℓ, hℓ, rfl⟩
      exact finite_dualMap e.symm hKs hℓ
    · intro ℓ hℓ
      refine ⟨e.dualMap ℓ, finite_dualMap e hK hℓ, LinearMap.ext fun z => ?_⟩
      change ℓ (e (e.symm z)) = ℓ z
      rw [e.apply_symm_apply])
  let f := (stdPairEquiv n ds).trans (g.trans (stdPairEquiv n es).symm)
  have hf (h : StdSpace n ds) (z : Zq n es) :
      stdPair n es (f h) z = stdPair n ds h (e.symm z) :=
    congrArg (fun ℓ : E => ℓ.1 z) ((stdPairEquiv n es).apply_symm_apply (g (stdPairEquiv n ds h)))
  refine ⟨f, ?_, ?_⟩
  · intro k h
    apply stdPair_injective n es
    apply LinearMap.ext
    intro z
    rw [hf, stdPair_equivariant n ds, stdPair_equivariant n es,
      KFiniteDual.dual_apply_apply, KFiniteDual.dual_apply_apply, hf, hKs]
  · intro Y h
    apply stdPair_injective n es
    apply LinearMap.ext
    intro z
    rw [hf, stdPair_lie n ds, stdPair_lie n es, hf, hLies]

end Langlands.Archimedean.RealLanglandsDominance
