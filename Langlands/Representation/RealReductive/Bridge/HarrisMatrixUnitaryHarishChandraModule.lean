import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryStructure
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzConstituentReal
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryDiscreteSeries
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.UnitaryConnectedRealPointsProof

/-!
# The Harish-Chandra module of a Harris matrix realization of `U(n - 1, 1)`

A Harris matrix realization `T : HarrisMatrixRealRepresentation n Unit ()` carries a Lie action
`T.lie` of the matrix Lie algebra on the finite vectors of the matrix compact action, which
differentiates the group action along the matrix exponential curves (`T.differentiates`). This
module views `T` as a representation of the group `⁰G` of the real reductive group
`R₀ = (clozelNoncompactUnitary n).zeroReductive _` and shows that `T.lie` gives its
Harish-Chandra module in the sense of `IsHarishChandraModuleOf`.

The steps are: `U(n - 1, 1)` has inner type and `⁰G` is connected; the Lie algebra of `R₀` is the
matrix real form `X + σ(X) = 0`; its exponential is the matrix exponential curve; the
`K`-finite vectors for `R₀` are the finite vectors of the matrix compact action; these are smooth,
with iterated derivatives given by `T.lie`, so they form the Harish-Chandra space; and the
compact action and `T.lie`, pulled back along the inclusion of compact subgroups and the
complexification of the inclusion of Lie algebras, satisfy the `(𝔤, K)`-module conditions.
-/

noncomputable section

open Filter Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe h

variable (n : ℕ)

local notation "𝕄" => Unit → Matrix (Fin n) (Fin n) ℂ
local notation "G" => ↥(ClozelRealPlace.noncompactInvolution n).unitary

/-- `U(n - 1, 1)` is connected. -/
theorem connectedSpace_harrisMatrixNoncompactUnitary : ConnectedSpace G := by
  refine connectedSpace_iff_connectedComponent.mpr ⟨1, Set.eq_univ_of_forall fun g => ?_⟩
  obtain ⟨γ, hγ, h0, h1⟩ := exists_pi_signatureUnitary_curve (n := n) (fun _ : Unit => n - 1) g
  exact (isPreconnected_range hγ).subset_connectedComponent ⟨0, h0⟩ ⟨1, h1⟩

/-- `⁰G` of `U(n - 1, 1)` is connected. -/
theorem connectedSpace_harrisMatrixNoncompactUnitary_zeroGroup :
    ConnectedSpace (clozelNoncompactUnitary n).zeroGroup :=
  haveI := connectedSpace_harrisMatrixNoncompactUnitary n
  (clozelNoncompactUnitaryZeroGroupEquiv n).surjective.connectedSpace
    (clozelNoncompactUnitaryZeroGroupEquiv n).continuous

local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)

/-- The value at the unique index of the matrix exponential curve. -/
theorem harrisUnitaryExpCurve_val (X : HarrisUnitaryLieAlgebra n Unit)
    (hX : X ∈ harrisUnitaryRealForm n Unit ()) (t : ℝ) :
    (((harrisUnitaryExpCurve X hX t : G) : 𝕄ˣ) : 𝕄) () = NormedSpace.exp (t • X.matrices ()) :=
  rfl

/-- The exponential of the ambient algebra, read at the unique index. -/
theorem exp_unitMatrix_apply (X : 𝕄) : NormedSpace.exp X () = NormedSpace.exp (X ()) := by
  let := moduleNormedRing 𝕄
  let := moduleNormedAlgebra 𝕄
  have := moduleNormedRing_completeSpace 𝕄
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [Pi.tsum_apply hs]
  rfl

/-- The matrix exponential curve is the exponential of the ambient algebra. -/
theorem coe_harrisUnitaryExpCurve (X : HarrisUnitaryLieAlgebra n Unit)
    (hX : X ∈ harrisUnitaryRealForm n Unit ()) (t : ℝ) :
    (((harrisUnitaryExpCurve X hX t : G) : 𝕄ˣ) : 𝕄) = NormedSpace.exp (t • X.matrices) := by
  funext u
  cases u
  rw [harrisUnitaryExpCurve_val, exp_unitMatrix_apply]
  rfl

/-- The real Lie algebra of `⁰G` for `U(n - 1, 1)` is the matrix real form
`X + σ(X) = 0`. -/
theorem mem_zeroReductive_lieAlgebra_iff (X : 𝕄) :
    X ∈ (R₀).lieAlgebra ↔ HarrisUnitaryLieAlgebra.mk X ∈ harrisUnitaryRealForm n Unit () := by
  let σ := harrisArchimedeanInvolution n Unit ()
  let := moduleNormedRing 𝕄
  let := moduleNormedAlgebra 𝕄
  have := moduleNormedRing_completeSpace 𝕄
  have hd (Y : 𝕄) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const Y (0 : ℝ)
  constructor
  · intro hX
    have hcurve (t : ℝ) :
        NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X) = 1 := by
      obtain ⟨g, hg⟩ := ((R₀).mem_lieAlgebra.mp hX) t
      change ((((g : (clozelNoncompactUnitary n).zeroGroup) : G) : 𝕄ˣ) : 𝕄) =
        NormedSpace.exp (t • X) at hg
      have h := (σ.mem_unitary_iff
        (((g : (clozelNoncompactUnitary n).zeroGroup) : G) : 𝕄ˣ)).mp
        ((g : (clozelNoncompactUnitary n).zeroGroup) : G).2
      rwa [hg, involution_apply_exp, σ.apply_smul] at h
    have hprod : HasDerivAt
        (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • σ X)) (X + σ X) 0 := by
      simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
        (hd X).mul (hd (σ X))
    rw [funext hcurve] at hprod
    exact hprod.unique (hasDerivAt_const (0 : ℝ) (1 : 𝕄))
  · intro hX
    exact (R₀).mem_lieAlgebra.mpr fun t => ⟨⟨harrisUnitaryExpCurve _ hX t,
      mem_clozelNoncompactUnitary_zeroGroup n _⟩, coe_harrisUnitaryExpCurve n _ hX t⟩

/-- The matrix exponential curve starts at the identity. -/
theorem harrisUnitaryExpCurve_zero (X : HarrisUnitaryLieAlgebra n Unit)
    (hX : X ∈ harrisUnitaryRealForm n Unit ()) :
    harrisUnitaryExpCurve X hX 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_harrisUnitaryExpCurve, zero_smul, NormedSpace.exp_zero]
  rfl

/-- The exponential of `⁰G` along an element of its Lie algebra is the matrix exponential
curve. -/
theorem zeroReductive_exp_smul (X : (R₀).lieAlgebra) (t : ℝ) :
    (((R₀).exp (t • X) : (clozelNoncompactUnitary n).zeroGroup) : G) =
      harrisUnitaryExpCurve (HarrisUnitaryLieAlgebra.mk (X : 𝕄))
        ((mem_zeroReductive_lieAlgebra_iff n X).mp X.2) t := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_harrisUnitaryExpCurve]
  exact (R₀).coe_toUnits_exp (t • X)

variable {n}

/-- The representation of `⁰G` given by a Harris matrix realization. -/
def harrisMatrixZeroRepresentation (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup where
  Space := T.Space
  action := T.action.comp (clozelNoncompactUnitary n).zeroGroup.subtype
  continuous_action := T.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)

/-- The action of `g ∈ ⁰G` is the action of `g` by `T`. -/
@[simp]
theorem harrisMatrixZeroRepresentation_action (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (g : (clozelNoncompactUnitary n).zeroGroup) :
    (harrisMatrixZeroRepresentation T).action g = T.action (g : G) :=
  rfl

local notation "Vfin " T:max =>
  (FiniteVectors.subrepresentation
    (harrisMatrixCompactAction n Unit () (HarrisMatrixRealRepresentation.action T))).toSubmodule

/-- The `K`-finite vectors of `⁰G`, for the maximal compact subgroup of `R₀`, are the finite
vectors of the matrix compact action. -/
theorem mem_kFiniteVectors_zeroReductive_iff (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (v : T.Space) :
    v ∈ Langlands.Archimedean.kFiniteVectors
        (harrisMatrixZeroRepresentation T).toFrechet.linearRepresentation (R₀).maximalCompact ↔
      v ∈ Vfin T := by
  have hrange : (Set.range fun k : (R₀).maximalCompact =>
        T.action ((k : (clozelNoncompactUnitary n).zeroGroup) : G) v) =
      Set.range fun k : (clozelNoncompactUnitary n).maximalCompact => T.action (k : G) v := by
    ext w
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      rw [RealReductiveGroup.zeroReductive_maximalCompact, Subgroup.mem_subgroupOf] at hg
      exact ⟨⟨_, hg⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      have hk : (⟨(k : G), mem_clozelNoncompactUnitary_zeroGroup n _⟩ :
          (clozelNoncompactUnitary n).zeroGroup) ∈ (R₀).maximalCompact := by
        rw [RealReductiveGroup.zeroReductive_maximalCompact, Subgroup.mem_subgroupOf]
        exact k.2
      exact ⟨⟨_, hk⟩, rfl⟩
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ v).trans ?_
  refine Iff.trans ?_ (mem_kFiniteVectors_clozelNoncompactUnitary_iff T.action v)
  refine Iff.trans ?_ (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ v).symm
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : (R₀).maximalCompact =>
      T.action ((k : (clozelNoncompactUnitary n).zeroGroup) : G) v)) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : (clozelNoncompactUnitary n).maximalCompact =>
      T.action (k : G) v))
  rw [hrange]

/-- A compact-finite vector is differentiable along every one-parameter subgroup of `⁰G`, with
derivative given by the matrix Lie action. -/
theorem hasLieDerivativeFrechet_harrisMatrixZero (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (X : (R₀).lieAlgebra) (x : Vfin T) :
    HasLieDerivativeFrechet (R₀) (harrisMatrixZeroRepresentation T).toFrechet X (x : T.Space)
      (T.lie (HarrisUnitaryLieAlgebra.mk (X : 𝕄)) x : T.Space) := by
  have hX := (mem_zeroReductive_lieAlgebra_iff n X).mp X.2
  have hd := (hasDerivAt_iff_tendsto_slope).mp
    (T.differentiates (HarrisUnitaryLieAlgebra.mk (X : 𝕄)) hX x)
  refine hd.congr fun t => ?_
  rw [slope_def_module, sub_zero, harrisUnitaryExpCurve_zero, map_one,
    one_apply_eq_self, ← zeroReductive_exp_smul]
  rfl

/-- The iterated derivatives of a compact-finite vector along words in the Lie algebra of `⁰G`
are given by the matrix Lie action. -/
theorem iteratedLieDerivativeFrechet_harrisMatrixZero
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (Xs : List (R₀).lieAlgebra)
    (x : Vfin T) :
    iteratedLieDerivativeFrechet (R₀) (harrisMatrixZeroRepresentation T).toFrechet Xs
        (x : T.Space) =
      ((Xs.foldr (fun (X : (R₀).lieAlgebra) y => T.lie (HarrisUnitaryLieAlgebra.mk (X : 𝕄)) y)
        x : Vfin T) : T.Space) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    refine (congrArg (lieDerivativeFrechet (R₀) (harrisMatrixZeroRepresentation T).toFrechet X)
      ih).trans ?_
    exact (hasLieDerivativeFrechet_harrisMatrixZero T X _).lieDerivativeFrechet_eq

/-- Compact-finite vectors are smooth vectors of the representation of `⁰G`. -/
theorem mem_smoothVectorsFrechet_harrisMatrixZero
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (x : Vfin T) :
    (x : T.Space) ∈ smoothVectorsFrechet (R₀) (harrisMatrixZeroRepresentation T).toFrechet := by
  intro Xs
  rw [iteratedLieDerivativeFrechet_harrisMatrixZero]
  refine ⟨fun X => ?_, ?_⟩
  · rw [iteratedLieDerivativeFrechet_harrisMatrixZero]
    exact hasLieDerivativeFrechet_harrisMatrixZero T X _
  · exact (harrisMatrixZeroRepresentation T).continuous_action.comp
      (continuous_id.prodMk continuous_const)

/-- The Harish-Chandra space of the representation of `⁰G` is the space of compact-finite
vectors. -/
theorem harishChandraSpace_harrisMatrixZero
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet = Vfin T := by
  ext x
  rw [mem_harishChandraSpace_iff]
  exact ⟨fun hx => (mem_kFiniteVectors_zeroReductive_iff T x).mp hx.1,
    fun hx => ⟨(mem_kFiniteVectors_zeroReductive_iff T x).mpr hx,
      mem_smoothVectorsFrechet_harrisMatrixZero T ⟨x, hx⟩⟩⟩

variable (n) in
/-- An element of the maximal compact subgroup of `⁰G` lies in the matrix compact subgroup. -/
theorem coe_mem_harrisUnitaryCompact (k : (R₀).maximalCompact) :
    ((k : (clozelNoncompactUnitary n).zeroGroup) : G) ∈ harrisUnitaryCompact n Unit () := by
  obtain ⟨g, hg⟩ := k
  rw [RealReductiveGroup.zeroReductive_maximalCompact, Subgroup.mem_subgroupOf] at hg
  rw [harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact]
  exact hg

variable (n) in
/-- The inclusion of the maximal compact subgroup of `⁰G` into the matrix compact subgroup. -/
def harrisZeroCompactHom : (R₀).maximalCompact →* harrisUnitaryCompact n Unit () where
  toFun k := ⟨((k : (clozelNoncompactUnitary n).zeroGroup) : G), coe_mem_harrisUnitaryCompact n k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (n) in
/-- The inclusion of compact subgroups is continuous. -/
theorem continuous_harrisZeroCompactHom : Continuous (harrisZeroCompactHom n) := by
  apply continuous_induced_rng.2
  change Continuous fun k : (R₀).maximalCompact =>
    ((k : (clozelNoncompactUnitary n).zeroGroup) : G)
  exact continuous_subtype_val.comp continuous_subtype_val

section ComplexifiedInclusion

variable {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A]
  (𝔩 : LieSubalgebra ℝ A)

/-- The complex-linear extension `ℂ ⊗_ℝ 𝔩 → A` of the inclusion of a real Lie subalgebra `𝔩`
of an associative complex algebra `A`. -/
def complexifiedInclusionLinear : ℂ ⊗[ℝ] 𝔩 →ₗ[ℂ] A :=
  LinearMap.liftBaseChange ℂ 𝔩.incl.toLinearMap

/-- `a ⊗ X ↦ a X`. -/
theorem complexifiedInclusionLinear_tmul (z : ℂ) (X : 𝔩) :
    complexifiedInclusionLinear 𝔩 (z ⊗ₜ[ℝ] X) = z • (X : A) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The complexification `ℂ ⊗_ℝ 𝔩 → A` of the inclusion of a real Lie subalgebra, as a
homomorphism of complex Lie algebras for the commutator bracket of `A`: on pure tensors,
`⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆` maps to `a b (X Y - Y X) = (a X)(b Y) - (b Y)(a X)`. -/
def complexifiedInclusion : ℂ ⊗[ℝ] 𝔩 →ₗ⁅ℂ⁆ A :=
  { complexifiedInclusionLinear 𝔩 with
    map_lie' := fun {Y Z} => by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Ring.lie_def]
      induction Y using TensorProduct.inductionOn with
      | tmul a X =>
        induction Z using TensorProduct.inductionOn with
        | tmul b X' =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, complexifiedInclusionLinear_tmul,
            complexifiedInclusionLinear_tmul, complexifiedInclusionLinear_tmul,
            LieSubalgebra.coe_bracket, Ring.lie_def, smul_sub, smul_mul_smul_comm,
            smul_mul_smul_comm, mul_comm b a]
        | add Z₁ Z₂ h₁ h₂ =>
          rw [lie_add, map_add, h₁, h₂, map_add, mul_add, add_mul]
          abel
      | add Y₁ Y₂ h₁ h₂ =>
        rw [add_lie, map_add, h₁, h₂, map_add, mul_add, add_mul]
        abel }

/-- The Lie homomorphism has the underlying linear map `complexifiedInclusionLinear`. -/
theorem complexifiedInclusion_apply (Y : ℂ ⊗[ℝ] 𝔩) :
    complexifiedInclusion 𝔩 Y = complexifiedInclusionLinear 𝔩 Y :=
  rfl

end ComplexifiedInclusion

variable (n) in
/-- The complexified Lie algebra of `⁰G` maps to the matrix Lie algebra, as complex Lie
algebras. -/
def harrisZeroLieHom : (R₀).complexLieAlgebra →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit :=
  complexifiedInclusion (A := 𝕄) (R₀).lieAlgebra

variable (n) in
/-- The matrices of the image of `Y` are `complexifiedInclusionLinear` of `Y`. -/
@[simp]
theorem harrisZeroLieHom_matrices (Y : (R₀).complexLieAlgebra) :
    (harrisZeroLieHom n Y).matrices = complexifiedInclusionLinear (R₀).lieAlgebra Y :=
  rfl

variable (n) in
/-- The element `1 ⊗ X` maps to the matrix `X`. -/
theorem harrisZeroLieHom_one_tmul (X : (R₀).lieAlgebra) :
    harrisZeroLieHom n ((1 : ℂ) ⊗ₜ[ℝ] X) = HarrisUnitaryLieAlgebra.mk (X : 𝕄) := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [harrisZeroLieHom_matrices, complexifiedInclusionLinear_tmul, one_smul]
  rfl

variable (n) in
/-- A tangent curve of the Harish-Chandra pair of `⁰G` maps to a tangent curve of the matrix
pair, with the image tangent vector: a derivative in the ambient algebra gives the derivatives of
the matrix entries. -/
theorem isTangent_harrisZero {γ : ℝ → (R₀).maximalCompact} {X : (R₀).complexLieAlgebra}
    (hγ : (R₀).IsPairTangent γ X) :
    (harrisUnitaryStabilizerPair n Unit ()).IsTangent (fun t => harrisZeroCompactHom n (γ t))
      (harrisZeroLieHom n X) := by
  obtain ⟨h0, Y, rfl, hY⟩ := hγ
  refine ⟨?_, fun i a b => ?_⟩
  · beta_reduce
    rw [h0, map_one]
    rfl
  rw [harrisZeroLieHom_one_tmul, HarrisUnitaryLieAlgebra.matrices_mk]
  let := moduleNormedRing 𝕄
  let := moduleNormedAlgebra 𝕄
  let ev : 𝕄 →L[ℝ] ℂ :=
    { toFun := fun M => M i a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply i).matrix_elem a b }
  exact ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hY

variable (n) in
/-- The matrix adjoint action of the image of `k` corresponds to the adjoint action of `k` on the
complexified Lie algebra of `⁰G`. -/
theorem harrisUnitaryStabilizerPair_ad_harrisZero (k : (R₀).maximalCompact)
    (X : (R₀).complexLieAlgebra) :
    (harrisUnitaryStabilizerPair n Unit ()).ad (harrisZeroCompactHom n k) (harrisZeroLieHom n X) =
      harrisZeroLieHom n ((R₀).harishChandraPair.ad k X) := by
  have hlin : (harrisUnitaryStabilizerPair n Unit ()).ad (harrisZeroCompactHom n k) ∘ₗ
      ((harrisZeroLieHom n : (R₀).complexLieAlgebra →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit) :
        (R₀).complexLieAlgebra →ₗ[ℂ] HarrisUnitaryLieAlgebra n Unit) =
      ((harrisZeroLieHom n : (R₀).complexLieAlgebra →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit) :
        (R₀).complexLieAlgebra →ₗ[ℂ] HarrisUnitaryLieAlgebra n Unit) ∘ₗ
        (R₀).harishChandraPair.ad k := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z Y
    apply HarrisUnitaryLieAlgebra.ext
    change ((((harrisZeroCompactHom n k : harrisUnitaryCompact n Unit ()) :
        HarrisUnitaryGroup n Unit ()).1 : 𝕄ˣ) : 𝕄) * (z • (Y : 𝕄)) *
        ((((harrisZeroCompactHom n k : harrisUnitaryCompact n Unit ()) :
          HarrisUnitaryGroup n Unit ()).1)⁻¹ : 𝕄ˣ) =
      z • ((((R₀).toUnits (k : (clozelNoncompactUnitary n).zeroGroup) : 𝕄ˣ) : 𝕄) * (Y : 𝕄) *
        ((((R₀).toUnits (k : (clozelNoncompactUnitary n).zeroGroup))⁻¹ : 𝕄ˣ) : 𝕄))
    rw [mul_smul_comm, smul_mul_assoc]
    rfl
  exact LinearMap.congr_fun hlin X

/-- The finite-vector representation and the Lie action of a Harris matrix realization, pulled
back along the maximal compact subgroup and the complexified Lie algebra of `⁰G`, satisfy the
`(𝔤, K)`-module conditions for the Harish-Chandra pair of `⁰G`. -/
theorem isGKModule_harrisZeroPullback (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (R₀).IsGKModule
      ((FiniteVectors.representation (harrisMatrixCompactAction n Unit () T.action)).comp
        (harrisZeroCompactHom n))
      (T.lie.comp (harrisZeroLieHom n)) := by
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := T.isGKModule
  refine ⟨fun v => ?_, fun v ℓ => (hcont v ℓ).comp (continuous_harrisZeroCompactHom n),
    fun γ X hγ v ℓ => hderiv _ _ (isTangent_harrisZero n hγ) v ℓ, fun k X v => ?_⟩
  · have : FiniteDimensional ℂ (FiniteVectors.orbitSpan
        (FiniteVectors.representation (harrisMatrixCompactAction n Unit () T.action)) v) := hfin v
    exact Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan
      (FiniteVectors.representation (harrisMatrixCompactAction n Unit () T.action)) v)
      (Submodule.span_mono (by
        rintro _ ⟨k, rfl⟩
        exact ⟨harrisZeroCompactHom n k, rfl⟩))
  · have h := hcov (harrisZeroCompactHom n k) (harrisZeroLieHom n X) v
    rw [harrisUnitaryStabilizerPair_ad_harrisZero] at h
    exact h

/-- The identification of the Harish-Chandra space of `⁰G` with the compact-finite vectors. -/
def harrisZeroHarishChandraEquiv (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet ≃ₗ[ℂ] Vfin T :=
  LinearEquiv.ofEq _ _ (harishChandraSpace_harrisMatrixZero T)

/-- The identification does not change the underlying vector. -/
@[simp]
theorem coe_harrisZeroHarishChandraEquiv (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (x : harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet) :
    (harrisZeroHarishChandraEquiv T x : T.Space) =
      (x : (harrisMatrixZeroRepresentation T).toFrechet.Space) :=
  rfl

/-- The inverse identification does not change the underlying vector. -/
@[simp]
theorem coe_harrisZeroHarishChandraEquiv_symm
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (x : Vfin T) :
    ((harrisZeroHarishChandraEquiv T).symm x : (harrisMatrixZeroRepresentation T).toFrechet.Space) =
      (x : T.Space) :=
  rfl

/-- The action of the maximal compact subgroup of `⁰G` on its Harish-Chandra space, given by the
Harris matrix realization. -/
def harrisZeroCompactRepresentation (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    Representation ℂ (R₀).maximalCompact
      (harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet) where
  toFun k := (harrisZeroHarishChandraEquiv T).symm.toLinearMap ∘ₗ
    FiniteVectors.representation (harrisMatrixCompactAction n Unit () T.action)
      (harrisZeroCompactHom n k) ∘ₗ (harrisZeroHarishChandraEquiv T).toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' k k' := by
    ext x
    simp
    rfl

/-- The action of the complexified Lie algebra of `⁰G` on its Harish-Chandra space, given by the
Lie action of the Harris matrix realization. -/
def harrisZeroLieAction (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (R₀).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet) :=
  (harrisZeroHarishChandraEquiv T).symm.lieConj.toLieHom.comp (T.lie.comp (harrisZeroLieHom n))

/-- The compact action is the group action of `T`. -/
theorem coe_harrisZeroCompactRepresentation_apply
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) (k : (R₀).maximalCompact)
    (x : harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet) :
    (harrisZeroCompactRepresentation T k x : (harrisMatrixZeroRepresentation T).toFrechet.Space) =
      T.action ((k : (clozelNoncompactUnitary n).zeroGroup) : G)
        (x : (harrisMatrixZeroRepresentation T).toFrechet.Space) :=
  rfl

/-- The Lie action is `T.lie` of the image in the matrix Lie algebra. -/
theorem coe_harrisZeroLieAction_apply (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (Y : (R₀).complexLieAlgebra)
    (x : harishChandraSpace (R₀) (harrisMatrixZeroRepresentation T).toFrechet) :
    (harrisZeroLieAction T Y x : (harrisMatrixZeroRepresentation T).toFrechet.Space) =
      (T.lie (harrisZeroLieHom n Y) (harrisZeroHarishChandraEquiv T x) : T.Space) :=
  rfl

/-- The actions given by a Harris matrix realization form the Harish-Chandra module of its
representation of `⁰G`. -/
theorem isHarishChandraModuleOf_harrisZero (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    IsHarishChandraModuleOf (R₀) (harrisMatrixZeroRepresentation T).toFrechet
      (harrisZeroCompactRepresentation T) (harrisZeroLieAction T) := by
  refine ⟨fun k x => rfl, fun X x => ?_, ?_⟩
  · have h := (hasLieDerivativeFrechet_harrisMatrixZero T X
      (harrisZeroHarishChandraEquiv T x)).lieDerivativeFrechet_eq
    rw [← harrisZeroLieHom_one_tmul] at h
    exact h.symm
  · exact Langlands.Shimura.isGKModule_of_linearEquiv (harrisZeroHarishChandraEquiv T).symm (fun k w => rfl)
      (isGKModule_harrisZeroPullback T)

end Langlands.RealReductive
