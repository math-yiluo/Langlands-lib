import Langlands.AbelianScheme.CurveNormalizationBranchResidues
import Langlands.AlgebraicGeometry.CompleteRationalDVR
import Langlands.AlgebraicGeometry.FiniteExtensionQuotientSupport
import WeilConjectures.RingTheory.CompletionFiniteExtensionDecomposition

/-! # The completed branch algebra of a finite curve extension -/

universe u

open IsLocalRing Langlands.AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]

private theorem surjective_rationalEvaluation {A : Type u} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) : Function.Surjective f :=
  fun c ↦ ⟨algebraMap k A c, f.commutes c⟩

private theorem rationalEvaluation_eq_of_isLocalRing {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra k A] (f g : A →ₐ[k] k) : f = g :=
  rationalEvaluation_eq_of_ker_eq ((ker_eq_maximalIdeal _ (surjective_rationalEvaluation f)).trans
    (ker_eq_maximalIdeal _ (surjective_rationalEvaluation g)).symm)

/-- A rational evaluation extends to the localization at its kernel. -/
def localizationRationalEvaluation {A : Type u} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) (p : Ideal A) [p.IsPrime] (hp : RingHom.ker f.toRingHom = p) :
    Localization.AtPrime p →ₐ[k] k := by
  let h (s : p.primeCompl) : IsUnit (f.toRingHom s) := isUnit_iff_ne_zero.mpr (by
    intro hs
    exact s.property ((SetLike.ext_iff.mp hp (s : A)).mp (RingHom.mem_ker.mpr hs)))
  let F : Localization.AtPrime p →+* k := IsLocalization.lift h
  refine { F with commutes' := ?_ }
  intro c
  change F (algebraMap k (Localization.AtPrime p) c) = (algebraMap k k) c
  rw [IsScalarTower.algebraMap_apply k A (Localization.AtPrime p)]
  exact (IsLocalization.lift_eq (S := Localization.AtPrime p) h _).trans (f.commutes c)

@[simp]
theorem localizationRationalEvaluation_algebraMap {A : Type u} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) (p : Ideal A) [p.IsPrime] (hp : RingHom.ker f.toRingHom = p) (a : A) :
    localizationRationalEvaluation f p hp (algebraMap A (Localization.AtPrime p) a) = f a := by
  unfold localizationRationalEvaluation
  exact IsLocalization.lift_eq (S := Localization.AtPrime p) _ a

/-- A rational residue evaluation on a Noetherian local ring extends over its
maximal-ideal completion. -/
def completionRationalEvaluation {A : Type u} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] k) : AdicCompletion (maximalIdeal A) A →ₐ[k] k := by
  let m := maximalIdeal A
  let C := AdicCompletion m A
  let f₀ := Ideal.Quotient.lift m f.toRingHom
    (ker_eq_maximalIdeal _ (surjective_rationalEvaluation f)).ge
  refine { f₀.comp (AdicCompletion.evalOneₐ m).toRingHom with commutes' := ?_ }
  intro c
  change f₀ (AdicCompletion.evalOneₐ m (algebraMap k C c)) = c
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of]
  exact f.commutes c

@[simp]
theorem completionRationalEvaluation_algebraMap {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra k A] (f : A →ₐ[k] k) (a : A) :
    completionRationalEvaluation f (algebraMap A (AdicCompletion (maximalIdeal A) A) a) = f a := by
  change (Ideal.Quotient.lift (maximalIdeal A) f.toRingHom
    (ker_eq_maximalIdeal _ (surjective_rationalEvaluation f)).ge)
    (AdicCompletion.evalOneₐ (maximalIdeal A) (AdicCompletion.of (maximalIdeal A) A a)) = f a
  exact Ideal.Quotient.lift_mk (maximalIdeal A) f.toRingHom
    (ker_eq_maximalIdeal _ (surjective_rationalEvaluation f)).ge

private theorem surjective_residueAlgebraMap {A : Type u} [CommRing A] [IsLocalRing A]
    [Algebra k A] (f : A →ₐ[k] k) : Function.Surjective (algebraMap k (ResidueField A)) := by
  intro a
  obtain ⟨b, rfl⟩ := residue_surjective a
  refine ⟨f b, ?_⟩
  change residue A (algebraMap k A (f b)) = residue A b
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  rw [← ker_eq_maximalIdeal _ (surjective_rationalEvaluation f), RingHom.mem_ker]
  simp

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [IsNoetherianRing A] [Module.Finite A B]

/-- The completed augmentation ideal is the extension of the original rational point's kernel. -/
theorem ker_rationalEvaluation_primeLocalCompletion (p : PrimeSpectrum A)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = p.asIdeal) :
    (RingHom.ker ε.toRingHom).map (algebraMap A (primeLocalCompletion A p)) =
      RingHom.ker (completionRationalEvaluation (localizationRationalEvaluation ε p.asIdeal hε)).toRingHom := by
  let L := Localization.AtPrime p.asIdeal
  let C := primeLocalCompletion A p
  let e := completionRationalEvaluation (localizationRationalEvaluation ε p.asIdeal hε)
  change _ = RingHom.ker e.toRingHom
  rw [ker_eq_maximalIdeal _ (surjective_rationalEvaluation e), hε,
    IsScalarTower.algebraMap_eq A L C, ← Ideal.map_map,
    IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal L, ← AdicCompletion.maximalIdeal_eq_map]

set_option backward.isDefEq.respectTransparency false in
/-- Completion of a finite extension at a rational point gives a product of formal
branch discs when the local rings of the branches are discrete valuation rings with
rational residue fields. The equivalence respects the residue maps and does not kill
any element with nonzero image in a branch localization. -/
theorem exists_primeLocalCompletion_branchModel (p : PrimeSpectrum A)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = p.asIdeal)
    (ρ : p.asIdeal.primesOver B → B →ₐ[k] k)
    (hρ : ∀ q, RingHom.ker (ρ q).toRingHom = q.val)
    (hdvr : ∀ q : p.asIdeal.primesOver B, ∃ _ : IsDomain (Localization.AtPrime q.val),
      IsDiscreteValuationRing (Localization.AtPrime q.val)) :
    let C := primeLocalCompletion A p
    let εC := completionRationalEvaluation (localizationRationalEvaluation ε p.asIdeal hε)
    ∃ E : (C ⊗[A] B) ≃ₐ[k] (p.asIdeal.primesOver B → PowerSeries k),
      (∀ q b, PowerSeries.constantCoeff (E ((1 : C) ⊗ₜ[A] b) q) = ρ q b) ∧
      (∀ q c, PowerSeries.constantCoeff (E (algebraMap C (C ⊗[A] B) c) q) = εC c) ∧
      (∀ q b, algebraMap B (Localization.AtPrime q.val) b ≠ 0 →
        E ((1 : C) ⊗ₜ[A] b) q ≠ 0) := by
  let C := primeLocalCompletion A p
  let Q := p.asIdeal.primesOver B
  let D := C ⊗[A] B
  let L (q : Q) := Localization.AtPrime q.val
  let T (q : Q) := AdicCompletion (maximalIdeal (L q)) (L q)
  let εC := completionRationalEvaluation (localizationRationalEvaluation ε p.asIdeal hε)
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : Algebra B D := Algebra.TensorProduct.rightAlgebra (R := A) (A := C) (B := B)
  haveI : IsScalarTower k B D := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply k A B, ← IsScalarTower.algebraMap_apply A B D,
      IsScalarTower.algebraMap_apply k A D]
  obtain ⟨-, e, -, -, -⟩ := AdicCompletion.completion_finite_extension_decomposition A B p.asIdeal
  let τα (q : Q) := localizationRationalEvaluation (ρ q) q.val (hρ q)
  have hps (q : Q) : Nonempty (T q ≃ₐ[k] PowerSeries k) := by
    obtain ⟨hdom, hd⟩ := hdvr q
    haveI : IsDomain (L q) := hdom
    haveI : IsDiscreteValuationRing (L q) := hd
    exact nonempty_completionPowerSeriesAlgEquiv (L q) (surjective_residueAlgebraMap (τα q))
  let P (q : Q) := (hps q).some
  let E : D ≃ₐ[k] (Q → PowerSeries k) :=
    (e.restrictScalars k).trans (AlgEquiv.piCongrRight P)
  have hval (q : Q) (b : B) : E ((1 : C) ⊗ₜ[A] b) q = P q (algebraMap B (T q) b) :=
    congrArg (fun z : ∀ q : Q, T q ↦ P q (z q)) (e.commutes b)
  let cc : PowerSeries k →ₐ[k] k := { PowerSeries.constantCoeff with commutes' := fun _ ↦ rfl }
  refine ⟨E, ?_, ?_, ?_⟩
  · intro q b
    rw [hval]
    have he := rationalEvaluation_eq_of_isLocalRing (cc.comp (P q).toAlgHom)
      (completionRationalEvaluation (τα q))
    change (cc.comp (P q).toAlgHom) (algebraMap B (T q) b) = ρ q b
    rw [he, IsScalarTower.algebraMap_apply B (L q) (T q),
      completionRationalEvaluation_algebraMap, localizationRationalEvaluation_algebraMap]
  · intro q c
    let f := (cc.comp ((Pi.evalAlgHom k (fun _ : Q ↦ PowerSeries k) q).comp E.toAlgHom)).comp
      ((Algebra.ofId C D).restrictScalars k)
    exact congrArg (fun f : C →ₐ[k] k ↦ f c) (rationalEvaluation_eq_of_isLocalRing f εC)
  · intro q b hb
    obtain ⟨hdom, hd⟩ := hdvr q
    haveI : IsDomain (L q) := hdom
    haveI : IsDiscreteValuationRing (L q) := hd
    rw [hval]
    have hn : algebraMap B (T q) b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply B (L q) (T q)]
      exact (AdicCompletion.of_injective _ _).ne hb
    simpa only [map_zero] using (P q).injective.ne hn

end Langlands.AbelianScheme
