import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport

/-! # Compatible Cartan identifications from isometries of the restricted forms -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace SelfDualCompatibility

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

/-- If the pairing of a kernel restricts nondegenerately to the centralizer of `x`, the
self-dual measure `dZ x` is an additive Haar measure. -/
theorem dZ_isAddHaarMeasure (P : Kernel G ψ) {x : Space G}
    (hP : (P.pairing.form.restrict (Cartan G x)).Nondegenerate) :
    (P.dZ x).IsAddHaarMeasure := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : IsFiniteDimensionalOverLocalField F (Cartan G x) := ⟨inferInstance, inferInstance⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  have := IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  have := IsFiniteDimensionalOverLocalField.secondCountableTopology (h := hfd)
  have := IsFiniteDimensionalOverLocalField.compactOpenExhaustion (h := hfd)
  have hs : (P.pairing.form.restrict (Cartan G x)).IsSymm :=
    ⟨fun v w => P.pairing.symmetric.eq v.val w.val⟩
  exact isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ hs hP)

/-- A linear equivalence of centralizers that is an isometry for the two restricted
nondegenerate forms carries the self-dual measure of the first to that of the second. -/
theorem map_dZ (P : Kernel G ψ) (Q : Kernel H ψ) {x : Space G} {y : Space H}
    (hP : (P.pairing.form.restrict (Cartan G x)).Nondegenerate)
    (hQ : (Q.pairing.form.restrict (Cartan H y)).Nondegenerate)
    (e : Cartan G x ≃ₗ[F] Cartan H y)
    (he : ∀ v w, Q.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val) :
    (P.dZ x).map e = Q.dZ y := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have hPs : (P.pairing.form.restrict (Cartan G x)).IsSymm :=
    ⟨fun v w => P.pairing.symmetric.eq v.val w.val⟩
  have hQs : (Q.pairing.form.restrict (Cartan H y)).IsSymm :=
    ⟨fun v w => Q.pairing.symmetric.eq v.val w.val⟩
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ _ hPs hQs hP hQ e
    (LinearEquiv.refl F _) (fun v w => he v w) (by rw [LinearEquiv.det_refl, map_one])

/-- Suppose that the torus measures of two kernels at regular `x` and `y` correspond under
the exponential to the self-dual measures of the restricted forms, and that these restricted
forms are nondegenerate. Then every isometry of the two centralizers satisfies
`CompatibleAt`, with the self-dual measure as the common Lie measure. -/
theorem compatibleAt (P : Kernel G ψ) (Q : Kernel H ψ) {x : Space G} {y : Space H}
    (hx : Regular G x) (hy : Regular H y)
    (hP : (P.pairing.form.restrict (Cartan G x)).Nondegenerate)
    (hQ : (Q.pairing.form.restrict (Cartan H y)).Nondegenerate)
    (hPx : CartanExponential G x (P.dZ x) (P.measures x hx).dh)
    (hQy : CartanExponential H y (Q.dZ y) (Q.measures y hy).dh)
    (e : Cartan G x ≃ₗ[F] Cartan H y)
    (he : ∀ v w, Q.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val) :
    CompatibleAt P Q x y e :=
  ⟨he, hx, hy, P.dZ x, dZ_isAddHaarMeasure P hP, hPx, by rw [map_dZ P Q hP hQ e he]; exact hQy⟩

end SelfDualCompatibility

end Langlands.Endoscopy.LieKernel
