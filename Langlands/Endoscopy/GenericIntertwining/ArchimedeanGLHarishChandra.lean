import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLCoefficient
import Langlands.Representation.Archimedean.CompactFiniteSmoothness
import Langlands.Representation.Archimedean.SmoothHilbertExponential
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence

/-! # Harish-Chandra modules and parameter existence for Hilbert GL representations -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe w

variable {F : Type} [RCLike F] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) F
local notation "I" => matrixModel F n
local notation "K" => unitaryCompact F n

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
    (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F))
    (hK : R.maximalCompact = unitaryCompact F n) (hU : R.toUnits = MonoidHom.id _)
    (τ : HilbertRepresentation.{0,w} (GeneralLinear n F))
    (ha : Langlands.Archimedean.IsAdmissible τ.action R.maximalCompact)

include hK ha in
theorem harishChandraSpace_eq_smoothFinite :
    harishChandraSpace R τ.toFrechet = kFiniteSmoothVectors I τ.action K := by
  rw [harishChandraSpace_eq_kFiniteVectors R τ.toFrechet ha, ← hK, kFiniteSmoothVectors]
  symm
  apply inf_eq_right.mpr
  let : ProperSpace M := FiniteDimensional.proper ℝ M
  let : LocallyCompactSpace Mˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : MeasurableSpace Mˣ := borel _
  let : BorelSpace Mˣ := ⟨rfl⟩
  intro v hv
  exact isSmoothVector_of_normCompactFinite (Measure.haar : Measure Mˣ) R.maximalCompact
    R.maximalCompactHaar τ.action τ.continuous_action ha v hv

include hU in
theorem lieDerivativeFrechet_eq_matrix (X : R.lieAlgebra) {v : τ.Space}
    (hv : Langlands.Archimedean.IsSmoothVector I τ.action v) :
    lieDerivativeFrechet R τ.toFrechet X v = lieDerivative I τ.action X.val v := by
  have he (t : ℝ) : R.exp (t • X) = generalLinearRealExp F n X.val t := by
    apply Units.ext
    have h := R.coe_toUnits_exp (t • X)
    rw [hU] at h
    exact h
  have hd : HasDerivAt (fun t : ℝ => τ.action (R.exp (t • X)) v)
      (lieDerivative I τ.action X.val v) 0 := by
    simp_rw [he]
    have hf : HasMFDerivAt I 𝓘(ℝ, τ.Space) (fun g => τ.action g v)
        (generalLinearRealExp F n X.val 0)
        (mfderiv I 𝓘(ℝ, τ.Space) (fun g => τ.action g v) 1) := by
      rw [generalLinearRealExp_zero]
      exact (hv.mdifferentiableAt (by simp)).hasMFDerivAt
    have h := HasMFDerivAt.comp (f := generalLinearRealExp F n X.val) 0 hf
      (hasMFDerivAt_generalLinearRealExp F n X.val)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    apply h.hasDerivAt.congr_deriv
    change lieDerivative I τ.action ((1 : ℝ) • X.val) v = _
    rw [one_smul]
  apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
  simpa only [zero_add, zero_smul, RealReductiveGroup.exp_zero, map_one, one_apply_eq_self]
    using! hd.tendsto_slope_zero

include hK ha in
/-- The same compact-finite vectors in the Fréchet and matrix manifold models. -/
def smoothFiniteEquiv : harishChandraSpace R τ.toFrechet ≃ₗ[ℂ]
    kFiniteSmoothVectors I τ.action K :=
  LinearEquiv.ofEq _ _ (harishChandraSpace_eq_smoothFinite R hK τ ha)

include hK hU ha in
/-- Infinitesimal equivalence with an admissible irreducible Hilbert action implies
irreducibility of the block. -/
theorem block_irreducible (hi : τ.IsIrreducible) (b : Block F n)
    (h : IsInfinitesimallyEquivalent I τ.action K b.space) :
    IsIrreducibleGKModule b.gkRep b.gkLie := by
  have hHC := isHarishChandraModuleOf_harishChandra R τ.toFrechet
  have hirr := (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule
    (π := τ.toFrechet) (R := R) ha hHC).mp hi
  obtain ⟨e, heK, heX⟩ := h
  let E := smoothFiniteEquiv R hK τ ha
  let T := E.trans e
  have : Nontrivial (harishChandraSpace R τ.toFrechet) := hirr.1
  refine ⟨T.injective.nontrivial, ?_⟩
  intro P hPK hPX
  let Q := P.comap T.toLinearMap
  have hQK (k : R.maximalCompact) (v) (hv : v ∈ Q) :
      harishChandraKAction R τ.toFrechet k v ∈ Q := by
    let k' : K := ⟨k.val, hK ▸ k.property⟩
    obtain ⟨hk, he⟩ := heK k' (E v)
    have heq : T (harishChandraKAction R τ.toFrechet k v) =
        b.gkRep (unitaryCompactMatrix F n k') (T v) := by
      apply Subtype.ext
      change (e ⟨τ.action k'.val (E v), hk⟩ : GeneralLinear n F → ℂ) =
        Whittaker.rightTranslation ℂ _ (Unitary.toUnits (unitaryCompactMatrix F n k')) (e (E v))
      rw [he, toUnits_unitaryCompactMatrix]
    change T _ ∈ P
    rw [heq]
    exact hPK _ _ hv
  have hQX (X : R.lieAlgebra) (v) (hv : v ∈ Q) :
      harishChandraLieOperator R τ.toFrechet X v ∈ Q := by
    obtain ⟨hx, he⟩ := heX X.val (E v)
    have hx' : E (harishChandraLieOperator R τ.toFrechet X v) =
        ⟨lieDerivative I τ.action X.val (E v), hx⟩ :=
      Subtype.ext (lieDerivativeFrechet_eq_matrix R hU τ X (E v).property.1)
    have heq : T (harishChandraLieOperator R τ.toFrechet X v) =
        b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X.val) (T v) := by
      apply Subtype.ext
      change (e (E _) : GeneralLinear n F → ℂ) = _
      rw [hx', he]
      exact (kFiniteLie_one_tmul_apply_coe _ b.smooth (fun k _ f hf => b.translate k f hf)
        b.derivative X.val (T v)).symm
    change T _ ∈ P
    rw [heq]
    exact hPX _ _ hv
  have hQL (Y : R.complexLieAlgebra) (v) (hv : v ∈ Q) :
      harishChandraLieAction R τ.toFrechet Y v ∈ Q := by
    induction Y using TensorProduct.inductionOn with
    | tmul z X =>
      rw [harishChandraLieAction_tmul, LinearMap.smul_apply]
      exact Q.smul_mem _ (hQX X v hv)
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact Q.add_mem hX hY
  have hinj := Submodule.comap_injective_of_surjective (f := T.toLinearMap) T.surjective
  rcases hirr.2 Q hQK hQL with hb | ht
  · exact Or.inl (hinj (hb.trans ((Submodule.comap_bot _).trans
      (LinearMap.ker_eq_bot.mpr T.injective)).symm))
  · exact Or.inr (hinj (ht.trans (Submodule.comap_top _).symm))

include hK hU in
/-- An irreducible unitary GL representation has an irreducible admissible function
block obtained from a single nonzero coefficient functional. -/
theorem exists_irreducibleAdmissibleBlock (hu : τ.IsUnitary) (hi : τ.IsIrreducible) :
    ∃ b : Block F n, b.IsIrreducibleAdmissible ∧
      IsInfinitesimallyEquivalent I τ.action K b.space := by
  have : Nontrivial τ.Space := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : τ.Space)
  have hℓ : innerSL ℂ x ≠ 0 := fun h => hx (inner_self_eq_zero.mp
    (congrArg (fun ℓ : τ.Space →L[ℂ] ℂ => ℓ x) h))
  let b := coefficientBlock τ (innerSL ℂ x) hu
  have he := coefficientBlock_infinitesimal τ (innerSL ℂ x) hu hi hℓ
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary τ hi hu
  exact ⟨b, ⟨block_irreducible R hK hU τ hadm hi b he,
    block_admissible τ b he (hK ▸ hadm)⟩, he⟩

theorem glReal_maximalCompact (n : ℕ) : (glReal n).maximalCompact = unitaryCompact ℝ n := by
  ext g
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, mem_unitaryCompact_iff]
  rfl

theorem glComplex_maximalCompact (n : ℕ) : (glComplex n).maximalCompact = unitaryCompact ℂ n := by
  ext g
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, mem_unitaryCompact_iff]
  rfl

/-- Existence of a Langlands list for a real irreducible unitary Hilbert block. -/
theorem exists_realHilbertParameter (π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ))
    (hu : π.IsUnitary) (hi : π.IsIrreducible) : ∃ ds, IsRealHilbertParameter π ds := by
  obtain ⟨b, hb, he⟩ := exists_irreducibleAdmissibleBlock (glReal n)
    (glReal_maximalCompact n) rfl π hu hi
  obtain ⟨ds, hd⟩ := exists_realLanglandsParameter hb
  exact ⟨ds, b, hb, he, hd⟩

/-- Existence of a Langlands list for a complex irreducible unitary Hilbert block. -/
theorem exists_complexHilbertParameter (π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ))
    (hu : π.IsUnitary) (hi : π.IsIrreducible) : ∃ ds, IsComplexHilbertParameter π ds := by
  obtain ⟨b, hb, he⟩ := exists_irreducibleAdmissibleBlock (glComplex n)
    (glComplex_maximalCompact n) rfl π hu hi
  obtain ⟨ds, hd⟩ := exists_complexLanglandsParameter hb
  exact ⟨ds, b, hb, he, hd⟩

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
