import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice
import Langlands.Shimura.Unitary.CanonicalL2Automorphism
import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof

/-! # Normalized discrete data for the split pinned general linear group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Matrix
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Endoscopy.Truncation
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral.Pinned

variable (F : Type) [Field F] (n : ℕ)

abbrev group := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

instance affine : IsAffine (group F n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

instance affineHom : IsAffineHom (group F n).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (Fin n) (CommRingCat.of F)

theorem reductive : IsConnectedReductive (group F n) :=
  GeneralLinear.isConnectedReductiveStatement F (Fin n)

instance smooth : Smooth (group F n).X.hom := (reductive F n).smooth

variable [NumberField F]

local notation "G" => group F n
local notation "H" => AdelicGroupPoints F G
local notation "D" => RealCharacterDual F G
local notation "σ" => pinnedIso (CommRingCat.of F) n
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph F n

/-- The adelic automorphism induced by the split pinned involution. -/
def theta : H ≃ₜ* H := adelicPointsIso F σ

theorem theta_matrix (x : H) : E (theta F n x) = pinnedMatrix n (Adeles F) (E x) :=
  affinePointsEquiv_pinnedIso (CommRingCat.of F) n (CommAlgCat.of F (Adeles F)) x

theorem theta_sq (x : H) : theta F n (theta F n x) = x := by
  apply (E).injective
  rw [theta_matrix, theta_matrix, pinnedMatrix_involutive]

theorem theta_subgroup (x : H) : theta F n x ∈ canonicalRationalSubgroup F G ↔
    x ∈ canonicalRationalSubgroup F G := by
  refine ⟨fun h => ?_, fun h => map_mem_canonicalRationalSubgroup σ h⟩
  have h' : theta F n (theta F n x) ∈ canonicalRationalSubgroup F G :=
    map_mem_canonicalRationalSubgroup σ h
  rwa [theta_sq] at h'

private theorem scalar_inv {R : Type} [CommRing R] (s : Rˣ) :
    pinnedMatrix n R (Matrix.GeneralLinearGroup.scalar (Fin n) s) =
      (Matrix.GeneralLinearGroup.scalar (Fin n) s)⁻¹ := by
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv]
  change (-1 : R) ^ i.val * (Matrix.scalar (Fin n) s⁻¹.val) j.rev i.rev * (-1) ^ j.val =
    (Matrix.scalar (Fin n) s⁻¹.val) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, mul_comm _ (s⁻¹.val), mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · have hrev : j.rev ≠ i.rev := fun h => hij (by simpa using congrArg Fin.rev h.symm)
    simp [Matrix.scalar_apply, hij, hrev]

theorem theta_centre (hn : 0 < n) (z : H) (hz : z ∈ canonicalSubgroup F G) :
    theta F n z = z⁻¹ := by
  obtain ⟨s, _, hs⟩ := (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn z).mpr hz
  apply (E).injective
  rw [theta_matrix, map_inv, ← hs]
  exact scalar_inv n s

theorem theta_log (hn : 0 < n) (x : H) :
    characterLog F G (theta F n x) = -characterLog F G x := by
  let y := Multiplicative.ofAdd (characterLog F G x)
  let z := (positiveCentreLogEquiv F G (reductive F n)).symm y
  have hz : characterLog F G z.val = characterLog F G x := by
    change characterLogHom F G z.val = y
    rw [← positiveCentreLogEquiv_apply F G (reductive F n)]
    exact ContinuousMulEquiv.apply_symm_apply _ _
  have hmap (g : H) : characterLog F G (theta F n g) =
      realCharacterDualMap F G G (σ).hom (characterLog F G g) := characterLog_map F G G _ g
  rw [hmap, ← hz, ← hmap, theta_centre F n hn _ z.property]
  exact congrArg Multiplicative.toAdd (map_inv (characterLogHom F G) z.val)

/-- Pullback on the canonical quotient by the pinned involution. -/
def twist : Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G) :=
  canonicalL2Automorphism (theta F n) (theta_subgroup F n) centralSplitTorusCharacter
    (reductive F n) (d := 2) (by decide) (theta_sq F n)

abbrev Heights := EuclideanSpace ℝ (Fin 0)

private theorem ker_neg (V : Type) [AddCommGroup V] [Module ℝ V] :
    LinearMap.ker (1 - (-1 : V →ₗ[ℝ] V)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  simp only [LinearMap.mem_ker,
    sub_neg_eq_add, ← two_smul ℝ] at hx
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

/-- The split pinned origin, with trivial characters and zero fixed height. -/
def datum (hn : 0 < n) : Datum (reductive F n) Heights where
  θ := (theta F n).toMulEquiv
  ω := 1
  ξ := 1
  a := 1
  continuous_ξ := continuous_const
  normOne _ _ := rfl
  fixed _ _ _ := rfl
  transform _ _ := (one_mul 1).symm
  θa := -1
  log_θ := theta_log F n hn
  periodic := ⟨2, by decide, by simp⟩
  project := 0
  embed := 0
  project_embed _ := Subsingleton.elim _ _
  project_θ _ := rfl
  range_embed := by rw [LinearMap.range_zero, ker_neg]
  U := twist F n
  covariance := by
    intro g x
    have h := canonicalL2Automorphism_rightAction (theta F n) (theta_subgroup F n)
      centralSplitTorusCharacter (reductive F n) (d := 2) (by decide) (theta_sq F n)
      (theta F n g) x
    rw [theta_sq] at h
    simp [adjoint_apply]
    exact h.symm

/-- Since there are no fixed heights, the zero-height fibre carries full Haar measure. -/
def slice (hn : 0 < n) : Slice (datum F n hn) where
  measure := Measure.haar
  sfinite := inferInstance
  zero := Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _
  product := by
    have : IsProbabilityMeasure (volume : Measure Heights) := by
      rw [volume_euclideanSpace_eq_dirac]
      infer_instance
    have h : (fun p : H × Heights => p.1 * (datum F n hn).lift p.2) = Prod.fst := by
      funext p
      rw [show p.2 = 0 from Subsingleton.elim _ _, Datum.lift_zero, mul_one]
    rw [h]
    exact measurePreserving_fst

/-- Evaluation on the determinant identifies the real character dual with one line. -/
def determinantLine (hn : 0 < n) : D ≃ₗ[ℝ] ℝ := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d := GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)
  let e : ℤ ≃+ rationalCharacters G := AddEquiv.ofBijective (zmultiplesHom _ d)
    ⟨GeneralLinear.determinant_zsmul_injective, fun χ => by
      obtain ⟨m, hm⟩ := GeneralLinear.rationalCharacter_eq_zsmul_determinant χ
      exact ⟨m, hm.symm⟩⟩
  let q : D →ₗ[ℝ] ℝ :=
    { toFun := fun x => x d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective q ⟨?_, ?_⟩
  · intro x y h
    change x d = y d at h
    apply AddMonoidHom.ext
    intro χ
    obtain ⟨m, rfl⟩ := GeneralLinear.rationalCharacter_eq_zsmul_determinant χ
    rw [map_zsmul, map_zsmul, h]
  · intro r
    refine ⟨(zmultiplesHom _ r).comp e.symm.toAddMonoidHom, ?_⟩
    change e.symm d • r = r
    have hd : e.symm d = 1 := e.symm_apply_eq.mpr (by change d = (1 : ℤ) • d; simp)
    rw [hd, one_smul]

theorem determinant (hn : 0 < n) : centralDeterminant (datum F n hn).θa = 2 := by
  have : FiniteDimensional ℝ D := (determinantLine F n hn).symm.finiteDimensional
  let K := LinearMap.ker (1 - (-1 : D →ₗ[ℝ] D))
  have hK : K = ⊥ := ker_neg _
  have hfin : Module.finrank ℝ (D ⧸ K) = 1 := by
    have hf := K.finrank_quotient_add_finrank
    rw [(determinantLine F n hn).finrank_eq, Module.finrank_self, hK,
      finrank_bot, add_zero] at hf
    rwa [hK]
  have hm : centralQuotientMap (-1 : D →ₗ[ℝ] D) = (2 : ℝ) • 1 := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [centralQuotientMap_mk, LinearMap.smul_apply, Module.End.one_apply,
        ← Submodule.Quotient.mk_smul]
      simp [two_smul]
  change |LinearMap.det (centralQuotientMap (-1 : D →ₗ[ℝ] D))| = 2
  rw [hm, LinearMap.det_smul, hfin, map_one]
  norm_num

end Langlands.Stabilization.Spectral.Pinned
