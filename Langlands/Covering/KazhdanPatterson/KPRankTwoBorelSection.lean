import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryMoments
import Langlands.Representation.Unramified.SphericalBorelCoefficient
import Langlands.Global.RankinSelberg.UnramifiedWhittakerFactorizationProof
import Langlands.Global.AdelicGLInverseTranspose

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory Langlands.Correspondence Langlands.Unramified
open Langlands.Conductor.UnramifiedPrincipalSeries

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

section Local

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local notation "G" => GeneralLinear 2 F.Carrier
local notation "K" => sphericalOpenSubgroup F 1
local notation "hπ" => uniformizerUnit_isUniformizingElement F

private theorem hcard : IsResidueCardinality (F := F.Carrier)
    F.canonicalTopologicalData.residueCardinality := rfl

/-- The transformation laws for a scalar normalized section at a spherical place. -/
def IsSphericalBorelSection (z : Pair) (φ : G → ℂ) : Prop :=
  (∀ (b : Borel (F := F.Carrier) 1) g,
    φ (b.val * g) = (normalizedCharacter hπ 1 (hcard F) z b : ℂ) * φ g) ∧
  ∀ (k : K) g, φ (g * k.val) = φ g

private theorem principal_corner (z : Pair) (f : SphericalHeckeAlgebra F 1) :
    PairedHecke.corner F (principalSeries hπ 1 (hcard F) z)
      (principalSeries_smooth hπ 1 (hcard F) z) f = algebraMap ℂ _ (eval F z f) := by
  let A := PairedHecke.corner F (principalSeries hπ 1 (hcard F) z)
    (principalSeries_smooth hπ 1 (hcard F) z)
  let M := Module.End ℂ (fixedVectors (principalSeries hπ 1 (hcard F) z) (K).toSubgroup)
  let B := (Algebra.ofId ℂ M).comp (eval F z)
  have he (i : Fin 3) : A (standardHeckeElement F 1 i) = B (standardHeckeElement F 1 i) := by
    change A _ = algebraMap ℂ _ (kpSatakeEvaluation F (Eigenvalues.ofTuple z) _)
    rw [kpSatakeEvaluation_spec]
    apply LinearMap.ext
    intro x
    rw [Module.algebraMap_end_apply]
    exact corner_scalarPrincipalSeries_eq_smul F hπ (hcard F) z i x
  have hle : Algebra.adjoin ℂ (Set.range (standardHeckeElement F 1)) ≤ A.equalizer B := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact he i
  obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F 1 f
  have h := (AlgHom.mem_equalizer _ _ _).mp (hle hm)
  rw [map_mul, map_pow, map_mul, map_pow, ← he] at h
  exact (((standardHeckeElement_last_isUnit F 1).map A).pow m).mul_left_cancel h

/-- Right convolution in a local variable, at every evaluation point. -/
theorem IsSphericalBorelSection.integral {z : Pair} {φ : G → ℂ}
    (hφ : IsSphericalBorelSection F z φ) (f : SphericalHeckeAlgebra F 1) (x : G) :
    (∫ g, f g * φ (x * g) ∂sphericalHaar F 1) = eval F z f * φ x := by
  let I := principalSeries hπ 1 (hcard F) z
  let y : PrincipalSeries hπ 1 (hcard F) z := Induction.smoothFunctionOf _
    (Langlands.characterRepresentation (normalizedCharacter hπ 1 (hcard F) z)) φ hφ.1 K hφ.2
  let v : fixedVectors I (K).toSubgroup := ⟨y, fun k => by
    apply Subtype.ext
    apply Subtype.ext
    exact funext (hφ.2 k)⟩
  let L : PrincipalSeries hπ 1 (hcard F) z →ₗ[ℂ] ℂ :=
    { toFun := fun u => value hπ 1 u x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := PairedHecke.functional_corner F I (principalSeries_smooth hπ 1 (hcard F) z) f v L
  rw [principal_corner, Module.algebraMap_end_apply] at h
  exact h.symm

/-- The normalized Borel multiplier for the valuation used by the Hecke algebra. -/
def sectionCharacter (z : Pair) : Borel (F := F.Carrier) 1 →* ℂˣ :=
  normalizedCharacter hπ 1 (hcard F) z

end Local

open Langlands.Global CompletionPadic

variable {K : Type} [Field K] [NumberField K]

local notation "A" => AdelicGL K 2

/-- Insert a matrix at one finite place of the ordinary adelic group. -/
def sectionPlace (v : FinitePlace K) : FiniteLocalGL K 2 v →* A :=
  (AdelicGL.ofFinite K 2).toMonoidHom.comp (FiniteAdelicGL.localInclusion K 2 v).toMonoidHom

/-- Normalized covariance on the left and spherical invariance on the right
at one place, without any condition on the other coordinates. -/
def IsOrdinarySectionAt (v : FinitePlace K) (z : Pair) (φ : A → ℂ) : Prop :=
  let F := padicField v
  (∀ (b : Borel (F := F.Carrier) 1) x,
    φ (sectionPlace v b.val * x) = (sectionCharacter F z b : ℂ) * φ x) ∧
  ∀ (k : sphericalOpenSubgroup F 1) x, φ (x * sectionPlace v k.val) = φ x

/-- Scalar action on the full adelic section by a normalized spherical test. -/
theorem IsOrdinarySectionAt.integral {v : FinitePlace K} {z : Pair} {φ : A → ℂ}
    (hφ : IsOrdinarySectionAt v z φ) (f : SphericalHeckeAlgebra (padicField v) 1) (x : A) :
    (∫ g, f g * φ (x * sectionPlace v g) ∂sphericalHaar (padicField v) 1) =
      eval (padicField v) z f * φ x := by
  let a := FiniteAdelicGL.localProjection K 2 v (AdelicGL.finite K 2 x)
  let y := (sectionPlace v a)⁻¹ * x
  have hy : FiniteAdelicGL.localProjection K 2 v (AdelicGL.finite K 2 y) = 1 := by
    change FiniteAdelicGL.localProjection K 2 v (AdelicGL.finite K 2
      ((AdelicGL.ofFinite K 2 (FiniteAdelicGL.localInclusion K 2 v a))⁻¹ * x)) = 1
    rw [map_mul, map_inv, AdelicGL.finite_ofFinite, map_mul, map_inv,
      FiniteAdelicGL.localProjection_localInclusion]
    exact inv_mul_cancel a
  have hc (g : FiniteLocalGL K 2 v) : y * sectionPlace v g = sectionPlace v g * y :=
    RankinSelbergGlobal.UnramifiedWhittaker.ofFinite_localInclusion_comm K v y hy g
  let ψ := fun g => φ (sectionPlace v g * y)
  have hs : IsSphericalBorelSection (padicField v) z ψ := by
    constructor
    · intro b g
      unfold ψ
      rw [map_mul, mul_assoc, hφ.1]
      rfl
    · intro k g
      unfold ψ
      rw [map_mul, mul_assoc, ← hc, ← mul_assoc, hφ.2]
  have he (g : FiniteLocalGL K 2 v) : ψ (a * g) = φ (x * sectionPlace v g) := by
    unfold ψ
    rw [map_mul, mul_assoc, ← hc, ← mul_assoc, show sectionPlace v a * y = x from mul_inv_cancel_left _ _]
  have h := hs.integral _ f a
  simp_rw [he] at h
  exact h.trans (by simp [ψ, y])

end Langlands.KazhdanPatterson.RankTwoMoments
