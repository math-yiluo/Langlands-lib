import Langlands.Shimura.PEL.HarrisSmallCoefficients
import Langlands.Shimura.PEL.HarrisSmallRealRepresentations

/-! # Infinitesimal characters under a change of Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal Langlands.Archimedean _root_.Algebra UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

local notation "U₀" => UniversalEnvelopingAlgebra ℂ S.datum.complexLieAlgebra
local notation "U₁" => UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra

private abbrev envelopingHom : U₀ →ₐ[ℂ] U₁ :=
  lift ℂ ((ι ℂ).comp S.complexLieEquiv.toLieHom)

private abbrev envelopingInvHom : U₁ →ₐ[ℂ] U₀ :=
  lift ℂ ((ι ℂ).comp S.complexLieEquiv.symm.toLieHom)

private theorem envelopingHom_ι (X : S.datum.complexLieAlgebra) :
    S.envelopingHom (ι ℂ X) = ι ℂ (S.complexLieEquiv X) :=
  lift_ι_apply _ _ _

private theorem envelopingInvHom_ι (X : D.complexLieAlgebra) :
    S.envelopingInvHom (ι ℂ X) = ι ℂ (S.complexLieEquiv.symm X) :=
  lift_ι_apply _ _ _

/-- The induced equivalence of the complex enveloping algebras. -/
def envelopingEquiv : U₀ ≃ₐ[ℂ] U₁ :=
  AlgEquiv.ofAlgHom S.envelopingHom S.envelopingInvHom
    (by
      apply hom_ext
      apply LieHom.ext
      intro X
      change S.envelopingHom (S.envelopingInvHom (ι ℂ X)) = ι ℂ X
      rw [S.envelopingInvHom_ι, S.envelopingHom_ι, S.complexLieEquiv.apply_symm_apply])
    (by
      apply hom_ext
      apply LieHom.ext
      intro X
      change S.envelopingInvHom (S.envelopingHom (ι ℂ X)) = ι ℂ X
      rw [S.envelopingHom_ι, S.envelopingInvHom_ι, S.complexLieEquiv.symm_apply_apply])

@[simp]
theorem envelopingEquiv_ι (X : S.datum.complexLieAlgebra) :
    S.envelopingEquiv (ι ℂ X) = ι ℂ (S.complexLieEquiv X) :=
  S.envelopingHom_ι X

private theorem envelopingEquiv_mem_center_iff (z : U₀) :
    S.envelopingEquiv z ∈ Subalgebra.center ℂ U₁ ↔ z ∈ Subalgebra.center ℂ U₀ := by
  rw [← Subalgebra.map_center_eq S.envelopingEquiv, Subalgebra.mem_map]
  refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
  rintro ⟨w, hw, hwz⟩
  exact S.envelopingEquiv.injective hwz ▸ hw

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem lift_contragredient_small :
    lift ℂ (contragredientLie (S.datum.coefficientLie (S.smallCoefficient ρ))) =
      (lift ℂ (contragredientLie (D.coefficientLie ρ))).comp S.envelopingEquiv.toAlgHom := by
  apply hom_ext
  apply LieHom.ext
  intro X
  change lift ℂ (contragredientLie (S.datum.coefficientLie (S.smallCoefficient ρ))) (ι ℂ X) =
    lift ℂ (contragredientLie (D.coefficientLie ρ)) (S.envelopingEquiv (ι ℂ X))
  rw [S.envelopingEquiv_ι, lift_ι_apply, lift_ι_apply]
  change -(S.datum.coefficientLie (S.smallCoefficient ρ) X).dualMap =
    -(D.coefficientLie ρ (S.complexLieEquiv X)).dualMap
  rw [S.coefficientLie_small]

/-- Lie action intertwiners also intertwine the enveloping actions across the two algebras. -/
theorem envelopingEquiv_lift_intertwines
    {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
    (r₀ : S.datum.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M₀)
    (r : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M) (b : M₀ ≃ₗ[ℂ] M)
    (hb : ∀ X x, b (r₀ X x) = r (S.complexLieEquiv X) (b x)) (z : U₀) :
    b.conjAlgEquiv ℂ (lift ℂ r₀ z) = lift ℂ r (S.envelopingEquiv z) := by
  have h : (b.conjAlgEquiv ℂ).toAlgHom.comp (lift ℂ r₀) =
      (lift ℂ r).comp S.envelopingEquiv.toAlgHom := by
    apply hom_ext
    apply LieHom.ext
    intro X
    change b.conjAlgEquiv ℂ (lift ℂ r₀ (ι ℂ X)) = lift ℂ r (S.envelopingEquiv (ι ℂ X))
    rw [S.envelopingEquiv_ι, lift_ι_apply, lift_ι_apply]
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    change b (r₀ X (b.symm (b x))) = r (S.complexLieEquiv X) (b x)
    rw [b.symm_apply_apply]
    exact hb X x
  exact AlgHom.congr_fun h z

variable [IsScalarTower E F A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1000000 in
/-- The same central scalars act on the two representations and the coefficient duals. -/
theorem smallRepresentation_dualInfinitesimalCharacter_iff (P : RealRepresentation D C) :
    HasDualInfinitesimalCharacter S.datum (S.charts C) (S.smallCoefficient ρ)
        (S.smallRepresentation C P) ↔ HasDualInfinitesimalCharacter D C ρ P := by
  let Q : RealRepresentation S.datum (S.charts C) := S.smallRepresentation C P
  let b : Q.finitePart.toSubmodule ≃ₗ[ℂ] P.finitePart.toSubmodule :=
    (S.realPairEquiv C).finitePartEquiv P
  let B : Module.End ℂ Q.finitePart.toSubmodule ≃ₐ[ℂ] Module.End ℂ P.finitePart.toSubmodule :=
    b.conjAlgEquiv ℂ
  change HasDualInfinitesimalCharacter S.datum (S.charts C) (S.smallCoefficient ρ) Q ↔ _
  have hscalar (z : U₀) (c : ℂ) :
      (lift ℂ (contragredientLie (S.datum.coefficientLie (S.smallCoefficient ρ))) z = c • 1 ∧
        lift ℂ Q.lie z = c • 1) ↔
      lift ℂ (contragredientLie (D.coefficientLie ρ)) (S.envelopingEquiv z) = c • 1 ∧
        lift ℂ P.lie (S.envelopingEquiv z) = c • 1 := by
    refine and_congr ?_ ?_
    · exact congrArg (· = c • 1) (AlgHom.congr_fun (S.lift_contragredient_small ρ) z) |>.to_iff
    · have h : B (lift ℂ Q.lie z) = lift ℂ P.lie (S.envelopingEquiv z) :=
        S.envelopingEquiv_lift_intertwines Q.lie P.lie b ((S.realPairEquiv C).finitePartEquiv_lie P) z
      have hB : B (c • 1) = c • 1 := by rw [map_smul, map_one]
      exact B.injective.eq_iff.symm.trans (by rw [h, hB])
  constructor
  · intro h z
    obtain ⟨z₀, hz₀⟩ := S.envelopingEquiv.surjective z.val
    obtain ⟨c, hc⟩ := h ⟨z₀, (S.envelopingEquiv_mem_center_iff z₀).mp (hz₀.symm ▸ z.property)⟩
    exact ⟨c, hz₀ ▸ (hscalar z₀ c).mp hc⟩
  · intro h z₀
    obtain ⟨c, hc⟩ := h ⟨S.envelopingEquiv z₀,
      (S.envelopingEquiv_mem_center_iff z₀).mpr z₀.property⟩
    exact ⟨c, (hscalar z₀ c).mpr hc⟩

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
