import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicEisensteinStandardizationReduction

/-! # The Weyl expansion for a cuspidal inducing section -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Aubert.General.RationalPointFamily
  RealTorusSpace Langlands.Group.RelativeWeylIndexing

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- In the convergent chamber, a cuspidal inducing section contributes to a
cuspidal Levi test through Weyl conjugations with the whole source Levi. -/
def EisensteinCuspidalInducingWeylExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
        fam.IsCuspidalAlong I φ →
        ∀ J : StandardIndex F G fam.i fam.ν,
          ∃ (k : ℕ) (n : Fin k → normalizerPoints fam.i)
            (c : Fin k → (fam.M J ⟶ fam.M I)) (π : Fin k → (fam.P J ⟶ fam.M J)),
            (∀ t, IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (n t).val (c t)) ∧
            (∀ t, fam.l J ≫ π t = 𝟙 (fam.M J)) ∧
            (∀ t, ∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk (n t)) α ∈
              positiveRelativeRoots fam.i fam.ν) ∧
            ∃ R : ℝ, ∀ lam, (fam.rootPresentation I).IsRegularParameter
                (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
                fam.maximalSplit.isSplitSubtorus.1 R lam →
              ∀ ψ, fam.IsLeviCuspForm (K.comap (ofInfinite F G).toMonoidHom) rho J ψ → ∀ g,
                fam.leviPairing J (fam.constantTerm J
                    ((fam.isIwasawaCompact_of_minimal hK I).eisensteinSeries φ lam)) g ψ =
                  ∑ t, fam.leviPairing J (fam.constantTerm J
                    ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
                      (fam.iU I) (fam.iU J ≫ fam.p J) (n t).val φ lam)) g ψ

set_option maxHeartbeats 1500000 in
/-- The proper source terms vanish by cuspidality. On each remaining term,
the source inclusion is the identity by cancellation of the parabolic
immersion. -/
theorem eisensteinCuspidalInducingWeylExpansion :
    EisensteinCuspidalInducingWeylExpansionStatement.{u} := by
  intro F _ _ G _ _ _ fam _ _ K hK hKmax hKlevi N d rho hsmooth hrho I φ hφ hcusp J
  classical
  obtain ⟨k, I', f, n, c, π, φ', hSource, hf, hW, hπ, hPos, _, R, hR⟩ :=
    eisensteinCuspidalTestSourcedIntertwiningExpansion F G fam K hK hKmax hKlevi
      (N := N) (d := d) rho hsmooth hrho I φ hφ J
  let Good := {t : Fin k // I' t = I}
  let e := Fintype.equivFin Good
  let c₀ (t : Good) : fam.M J ⟶ fam.M I := t.property ▸ c t.val
  have hW₀ {I₀ : StandardIndex F G fam.i fam.ν} (hI₀ : I₀ = I)
      (w : normalizerPoints fam.i) (b : fam.M J ⟶ fam.M I₀)
      (hw : IsWeylConjugation (fam.p I₀) (fam.l I₀) (fam.p J) (fam.l J) w.val b) :
      IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w.val (hI₀ ▸ b) := by
    subst I₀
    exact hw
  refine ⟨Fintype.card Good, fun t => n (e.symm t).val, fun t => c₀ (e.symm t),
    fun t => π (e.symm t).val,
    fun t => hW₀ (e.symm t).property _ _ (hW (e.symm t).val),
    fun t => hπ (e.symm t).val, fun t => hPos (e.symm t).val, R, ?_⟩
  intro lam hlam ψ hψ g
  let term (t : Fin k) := fam.leviPairing J (fam.constantTerm J
    ((fam.isIwasawaCompact_of_minimal hK (I' t)).intertwiningIntegral
      (fam.iU (I' t)) (fam.iU J ≫ fam.p J) (n t).val (φ' t) (parameterRestrict (f t) lam))) g ψ
  let full (t : Fin k) := fam.leviPairing J (fam.constantTerm J
    ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
      (fam.iU I) (fam.iU J ≫ fam.p J) (n t).val φ lam)) g ψ
  have hZero : ∑ t : {t : Fin k // I' t ≠ I}, term t.val = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hφt : φ' t.val = 0 :=
      (hSource t.val).2.trans (hcusp _ (lt_of_le_of_ne (hSource t.val).1 t.property))
    simp [term, hφt, IsIwasawaCompact.intertwiningIntegral, IsIwasawaCompact.intertwiningIntegrand,
      IsIwasawaCompact.parameterTwist, StandardParabolicFamily.constantTerm, subgroupConstantTerm,
      StandardParabolicFamily.leviPairing, StandardParabolicFamily.leviPairingIntegrand]
  have hSame {I₀ : StandardIndex F G fam.i fam.ν} (hI₀ : I₀ = I)
      (j₀ : fam.P I₀ ⟶ fam.P I) (hcomp : j₀ ≫ fam.p I = fam.p I₀)
      (φ₀ : AdelicGroupPoints F G → ℂ) (hφ₀ : φ₀ = fam.constantTerm I₀ φ)
      (w : normalizerPoints fam.i) :
      fam.leviPairing J (fam.constantTerm J
        ((fam.isIwasawaCompact_of_minimal hK I₀).intertwiningIntegral
          (fam.iU I₀) (fam.iU J ≫ fam.p J) w.val φ₀ (parameterRestrict j₀ lam))) g ψ =
        fam.leviPairing J (fam.constantTerm J
          ((fam.isIwasawaCompact_of_minimal hK I).intertwiningIntegral
            (fam.iU I) (fam.iU J ≫ fam.p J) w.val φ lam)) g ψ := by
    subst I₀
    let : Mono (fam.p I).hom.hom := (fam.isCompatible I).parabolic.isClosedSubgroup.mono_overHom
    let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map
      (inferInstance : Mono (fam.p I).hom.hom)
    have hj₀ : j₀ = 𝟙 _ := (cancel_mono (fam.p I)).mp (by simpa only [Category.id_comp] using hcomp)
    rw [hj₀, parameterRestrict_id, LinearMap.id_apply, hφ₀,
      fam.constantTerm_eq_self_of_automorphicOn I hφ]
  calc
    _ = ∑ t, term t := hR lam hlam ψ hψ g
    _ = ∑ t : Good, term t.val := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun t : Fin k => I' t = I) term, hZero, add_zero]
    _ = ∑ t : Good, full t.val := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact hSame t.property (f t.val) (hf t.val) (φ' t.val) (hSource t.val).2 (n t.val)
    _ = ∑ t : Fin (Fintype.card Good), full (e.symm t).val :=
      (Equiv.sum_comp e.symm (fun t : Good => full t.val)).symm

end Langlands.Global
