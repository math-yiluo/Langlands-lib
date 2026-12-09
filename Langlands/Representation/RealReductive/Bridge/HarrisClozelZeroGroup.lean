import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryInfinitesimalCharacter
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryDiscreteSeries
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests
import Langlands.Representation.RealReductive.HarishChandraModule

/-!
# The Harris norm-one group as `⁰G` of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.FiniteVectors

variable {K K' : Type*} [Group K] [Group K'] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Finiteness of a vector is unchanged by composing the representation with a surjective
group homomorphism: the two orbits are the same set. -/
theorem isFiniteVector_comp_iff (ρ : Representation ℂ K V) (κ : K' →* K)
    (hκ : Function.Surjective κ) (v : V) :
    IsFiniteVector (ρ.comp κ) v ↔ IsFiniteVector ρ v := by
  have horb : orbitSpan (ρ.comp κ) v = orbitSpan ρ v := by
    unfold orbitSpan
    congr 1
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨κ k, rfl⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨k', rfl⟩ := hκ k
      exact ⟨k', rfl⟩
  unfold IsFiniteVector
  rw [horb]

end Langlands.FiniteVectors

namespace Langlands.Archimedean.HarishChandraPair

variable {K K' : Type*} [Group K] [Group K'] [TopologicalSpace K] [TopologicalSpace K']
  {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
  {P : HarishChandraPair K L} {P' : HarishChandraPair K' L'}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Pulling back a `(𝔤, K)`-module.** Let `κ : K' → K` be a continuous surjective group
homomorphism and `φ : 𝔤' → 𝔤` a homomorphism of complex Lie algebras carrying the tangent
relation of `P'` into that of `P` and intertwining the adjoint actions. A `(𝔤, K)`-module
`(ρ, π)` for `P` gives the `(𝔤', K')`-module `(ρ ∘ κ, π ∘ φ)` for `P'`. -/
theorem IsGKModule.comap {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : P.IsGKModule ρ π) (κ : K' →* K) (hκ : Continuous κ) (hκs : Function.Surjective κ)
    (φ : L' →ₗ⁅ℂ⁆ L)
    (htan : ∀ (γ : ℝ → K') (X : L'), P'.IsTangent γ X → P.IsTangent (fun t => κ (γ t)) (φ X))
    (had : ∀ (k : K') (X : L'), φ (P'.ad k X) = P.ad (κ k) (φ X)) :
    P'.IsGKModule (ρ.comp κ) (π.comp φ) := by
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := h
  refine ⟨fun v => (FiniteVectors.isFiniteVector_comp_iff ρ κ hκs v).mpr (hfin v),
    fun v ℓ => (hcont v ℓ).comp hκ, fun γ X hγ v ℓ => hderiv _ _ (htan γ X hγ) v ℓ,
    fun k X v => ?_⟩
  change ρ (κ k) (π (φ X) v) = π (φ (P'.ad k X)) (ρ (κ k) v)
  rw [had]
  exact hcov _ _ _

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.Archimedean Langlands.Algebra
open scoped TensorProduct

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable (n : ℕ)

/-! ## The group and its compact subgroup -/

/-- The Harris norm-one group `HarrisUnitaryGroup n Unit ()` is `⁰G` of the real reductive
group `clozelNoncompactZero n`, as a topological group. -/
def harrisClozelZeroEquiv :
    HarrisUnitaryGroup n Unit () ≃ₜ* (clozelNoncompactZero n).zeroGroup :=
  (clozelNoncompactUnitaryZeroGroupEquiv n).trans
    (topSubgroupEquiv _ (RealReductiveGroup.zeroReductive_zeroGroup_eq_top _ _
      (clozelNoncompactUnitary_zeroGroup n)))

@[simp] theorem coe_harrisClozelZeroEquiv (g : HarrisUnitaryGroup n Unit ()) :
    ((harrisClozelZeroEquiv n g : (clozelNoncompactZero n).zeroGroup) :
      (clozelNoncompactUnitary n).zeroGroup) = clozelNoncompactUnitaryZeroGroupEquiv n g :=
  rfl

variable {n}

/-- The maximal compact subgroup of `clozelNoncompactZero n` consists of the elements of the
compact subgroup `harrisUnitaryCompact n Unit ()`. -/
theorem mem_clozelNoncompactZero_maximalCompact (g : (clozelNoncompactUnitary n).zeroGroup) :
    g ∈ (clozelNoncompactZero n).maximalCompact ↔
      (g : HarrisUnitaryGroup n Unit ()) ∈ harrisUnitaryCompact n Unit () := by
  rw [RealReductiveGroup.zeroReductive_maximalCompact, Subgroup.mem_subgroupOf,
    harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact]

variable (n)

/-- The compact subgroup `harrisUnitaryCompact n Unit ()` is the maximal compact subgroup of
`clozelNoncompactZero n`, as a topological group. -/
def harrisClozelCompactEquiv :
    harrisUnitaryCompact n Unit () ≃ₜ* (clozelNoncompactZero n).maximalCompact where
  toFun k := ⟨clozelNoncompactUnitaryZeroGroupEquiv n k,
    (mem_clozelNoncompactZero_maximalCompact _).mpr k.2⟩
  invFun k := ⟨(k : (clozelNoncompactUnitary n).zeroGroup),
    (mem_clozelNoncompactZero_maximalCompact _).mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_harrisClozelCompactEquiv (k : harrisUnitaryCompact n Unit ()) :
    (((harrisClozelCompactEquiv n k : (clozelNoncompactZero n).maximalCompact) :
      (clozelNoncompactUnitary n).zeroGroup) : HarrisUnitaryGroup n Unit ()) = k :=
  rfl

/-! ## The complexified Lie algebra -/

/-- The complexified Lie algebra `HarrisUnitaryLieAlgebra n Unit` of the Harris norm-one group
is `ℂ ⊗_ℝ 𝔤` for the Lie algebra `𝔤` of `clozelNoncompactZero n`: the inverse of
`clozelComplexLieEquiv n`. -/
def harrisClozelLieEquiv :
    HarrisUnitaryLieAlgebra n Unit ≃ₗ⁅ℂ⁆ (clozelNoncompactZero n).complexLieAlgebra :=
  (clozelComplexLieEquiv n).symm

variable {n}

/-- An element of the Lie algebra `𝔤` of `clozelNoncompactZero n`, read in
`HarrisUnitaryLieAlgebra n Unit`, lies in the real form of the Harris pair. -/
theorem harrisUnitaryRealForm_of_mem {X : 𝕄 n} (hX : X ∈ (clozelNoncompactZero n).lieAlgebra) :
    HarrisUnitaryLieAlgebra.mk X ∈ harrisUnitaryRealForm n Unit () :=
  mem_clozelNoncompactZero_lieAlgebra.mp hX

/-- Conversely, an element of the real form of the Harris pair lies in `𝔤`. -/
theorem mem_clozelNoncompactZero_lieAlgebra_of_mem {Y : HarrisUnitaryLieAlgebra n Unit}
    (hY : Y ∈ harrisUnitaryRealForm n Unit ()) :
    Y.matrices ∈ (clozelNoncompactZero n).lieAlgebra :=
  mem_clozelNoncompactZero_lieAlgebra.mpr hY

/-- `harrisClozelLieEquiv` sends an element `Y` of the real form to `1 ⊗ Y`. -/
theorem harrisClozelLieEquiv_of_mem {Y : HarrisUnitaryLieAlgebra n Unit}
    (hY : Y ∈ harrisUnitaryRealForm n Unit ()) :
    harrisClozelLieEquiv n Y =
      (1 : ℂ) ⊗ₜ[ℝ] (⟨Y.matrices, mem_clozelNoncompactZero_lieAlgebra_of_mem hY⟩ :
        (clozelNoncompactZero n).lieAlgebra) := by
  refine (clozelComplexLieEquiv n).symm_apply_eq.mpr ?_
  rw [clozelComplexLieEquiv_tmul, one_smul]
  rfl

/-- `harrisClozelLieEquiv⁻¹ (1 ⊗ X) = X`. -/
theorem harrisClozelLieEquiv_symm_tmul (X : (clozelNoncompactZero n).lieAlgebra) :
    (harrisClozelLieEquiv n).symm ((1 : ℂ) ⊗ₜ[ℝ] X) =
      HarrisUnitaryLieAlgebra.mk (X : 𝕄 n) := by
  change clozelComplexLieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X) = _
  rw [clozelComplexLieEquiv_tmul, one_smul]
  rfl

/-- **One-parameter subgroups.** For `X` in the Lie algebra of `clozelNoncompactZero n`, the
one-parameter subgroup `t ↦ exp (t • X)` is the exponential curve `harrisUnitaryExpCurve` of
the Harris norm-one group. -/
theorem exp_smul_eq_harrisUnitaryExpCurve (X : (clozelNoncompactZero n).lieAlgebra) (t : ℝ) :
    (((clozelNoncompactZero n).exp (t • X) : (clozelNoncompactUnitary n).zeroGroup) :
      HarrisUnitaryGroup n Unit ()) =
      harrisUnitaryExpCurve (HarrisUnitaryLieAlgebra.mk (X : 𝕄 n))
        (harrisUnitaryRealForm_of_mem X.2) t := by
  apply Subtype.ext
  apply Units.ext
  funext u
  cases u
  have h := congrFun ((clozelNoncompactZero n).coe_toUnits_exp (t • X)) ()
  rw [exp_productMatrices_apply] at h
  exact h

/-! ## Tangent curves and the adjoint action -/

/-- A tangent curve of the Harris pair is carried to a tangent curve of the pair of
`clozelNoncompactZero n`. -/
theorem isPairTangent_harrisClozel {γ : ℝ → harrisUnitaryCompact n Unit ()}
    {X : HarrisUnitaryLieAlgebra n Unit}
    (hγ : (harrisUnitaryStabilizerPair n Unit ()).IsTangent γ X) :
    (clozelNoncompactZero n).IsPairTangent (fun t => harrisClozelCompactEquiv n (γ t))
      (harrisClozelLieEquiv n X) := by
  have hγ' : IsHarrisUnitaryTangent (fun t => (γ t : HarrisUnitaryGroup n Unit ())) X := hγ
  have hσ := mem_harrisUnitaryLieModel_iff.mp hγ'.mem_lieModel
  have hX : X ∈ harrisUnitaryRealForm n Unit () := by
    change X.matrices + harrisArchimedeanInvolution n Unit () X.matrices = 0
    rw [hσ, add_neg_cancel]
  refine ⟨Subtype.ext (Subtype.ext hγ'.1), _, harrisClozelLieEquiv_of_mem hX, ?_⟩
  exact hγ'.hasDerivAt_matrix

/-- `ℂ`-linear extension of conjugation: `clozelComplexLieEquiv` intertwines the adjoint action
of the pair of `clozelNoncompactZero n` with conjugation in `Unit → M_n(ℂ)`. -/
theorem clozelComplexLieEquiv_pairAdjoint (k : (clozelNoncompactZero n).maximalCompact)
    (x : (clozelNoncompactZero n).complexLieAlgebra) :
    clozelComplexLieEquiv n ((clozelNoncompactZero n).pairAdjoint k x) =
      (((clozelNoncompactZero n).toUnits k : (𝕄 n)ˣ) : 𝕄 n) * clozelComplexLieEquiv n x *
        ((((clozelNoncompactZero n).toUnits k)⁻¹ : (𝕄 n)ˣ) : 𝕄 n) := by
  induction x using TensorProduct.inductionOn with
  | tmul z Y =>
    rw [RealReductiveGroup.pairAdjoint_tmul, clozelComplexLieEquiv_tmul,
      clozelComplexLieEquiv_tmul, RealReductiveGroup.coe_maximalCompactAdjoint, mul_smul_comm,
      smul_mul_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, mul_add, add_mul]

/-- `harrisClozelLieEquiv` intertwines the adjoint actions of the two compact groups. -/
theorem harrisClozelLieEquiv_ad (k : harrisUnitaryCompact n Unit ())
    (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisClozelLieEquiv n ((harrisUnitaryStabilizerPair n Unit ()).ad k X) =
      (clozelNoncompactZero n).pairAdjoint (harrisClozelCompactEquiv n k)
        (harrisClozelLieEquiv n X) := by
  refine (clozelComplexLieEquiv n).symm_apply_eq.mpr ?_
  have h : clozelComplexLieEquiv n (harrisClozelLieEquiv n X) = X :=
    (clozelComplexLieEquiv n).apply_symm_apply X
  rw [clozelComplexLieEquiv_pairAdjoint, h]
  rfl

/-- **Transport of `(𝔤, K)`-modules.** A `(𝔤_ℂ, K)`-module for the pair of
`clozelNoncompactZero n` gives a `(𝔤¹, K_c)`-module for the Harris pair, through
`harrisClozelCompactEquiv` and `harrisClozelLieEquiv`. -/
theorem isGKModule_harrisClozel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact V}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : (clozelNoncompactZero n).IsGKModule ρ dπ) :
    (harrisUnitaryStabilizerPair n Unit ()).IsGKModule
      (ρ.comp (harrisClozelCompactEquiv n).toMonoidHom)
      (dπ.comp (harrisClozelLieEquiv n).toLieHom) :=
  HarishChandraPair.IsGKModule.comap h _ (harrisClozelCompactEquiv n).continuous
    (harrisClozelCompactEquiv n).surjective _ (fun _ _ hγ => isPairTangent_harrisClozel hγ)
    harrisClozelLieEquiv_ad

/-! ## The centre of the enveloping algebra -/

/-- Reindexing a matrix by a permutation is conjugation by the permutation matrix. -/
theorem reindex_eq_conjLieB (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ π).toLieEquiv X =
      ComplexGenericLarge.conjLieB (VermaShifted.permUnit n π) X := by
  rw [ComplexGenericLarge.conjLieB_apply]
  change Matrix.reindex π π X = Equiv.Perm.permMatrix ℂ π⁻¹ * X * Equiv.Perm.permMatrix ℂ π
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- `harrisMatrixPlaceLie n Unit ()` followed by `harrisClozelLieEquiv` is `clozelMatrixLieEquiv`
after conjugation by the permutation matrix of `Fin.revPerm`. -/
theorem harrisClozelLieEquiv_comp_harrisMatrixPlaceLie :
    (harrisClozelLieEquiv n).toLieHom.comp (harrisMatrixPlaceLie n Unit ()) =
      clozelMatrixLieEquiv.toLieHom.comp
        (ComplexGenericLarge.conjLieB (VermaShifted.permUnit n Fin.revPerm)) := by
  refine LieHom.ext fun X => ?_
  have h : (harrisMatrixPlaceLie n Unit () X : 𝕄 n) =
      unitMatrixLieEquiv (ComplexGenericLarge.conjLieB (VermaShifted.permUnit n Fin.revPerm) X) := by
    funext u
    cases u
    rw [← reindex_eq_conjLieB]
    simp only [harrisMatrixPlaceLie]
    rfl
  change (clozelComplexLieEquiv n).symm (harrisMatrixPlaceLie n Unit () X) = _
  rw [h]
  rfl

/-- **The centres correspond.** For a representation `ψ` of the complexified Lie algebra of
`clozelNoncompactZero n` and `z ∈ Z(𝔤𝔩_n(ℂ))`, the action of `z` through
`harrisMatrixPlaceLie n Unit ()` and `harrisClozelLieEquiv` is the action of
`clozelCenterEquiv z`. -/
theorem lift_harrisMatrixPlaceLie_center {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ψ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ
        ((ψ.comp (harrisClozelLieEquiv n).toLieHom).comp (harrisMatrixPlaceLie n Unit ())) z =
      UniversalEnvelopingAlgebra.lift ℂ ψ (clozelCenterEquiv z : _) := by
  have hcomp : (ψ.comp (harrisClozelLieEquiv n).toLieHom).comp (harrisMatrixPlaceLie n Unit ()) =
      (ψ.comp clozelMatrixLieEquiv.toLieHom).comp
        (ComplexGenericLarge.conjLieB (VermaShifted.permUnit n Fin.revPerm)) := by
    refine LieHom.ext fun X => ?_
    have h := DFunLike.congr_fun (harrisClozelLieEquiv_comp_harrisMatrixPlaceLie (n := n)) X
    simp only [LieHom.comp_apply] at h ⊢
    rw [h]
  have hlift : UniversalEnvelopingAlgebra.lift ℂ
      ((ψ.comp clozelMatrixLieEquiv.toLieHom).comp
        (ComplexGenericLarge.conjLieB (VermaShifted.permUnit n Fin.revPerm))) =
      (UniversalEnvelopingAlgebra.lift ℂ (ψ.comp clozelMatrixLieEquiv.toLieHom)).comp
        (InfinitesimalCharacter.envMap
          (ComplexGenericLarge.conjLieB (VermaShifted.permUnit n Fin.revPerm))) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun X => ?_
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, InfinitesimalCharacter.envMap_ι]
  have hz := VermaShifted.envMap_conjLieB_permUnit n Fin.revPerm z
  rw [hcomp]
  refine (DFunLike.congr_fun hlift (z : VermaGL.glU n)).trans ?_
  refine (congrArg (UniversalEnvelopingAlgebra.lift ℂ (ψ.comp clozelMatrixLieEquiv.toLieHom))
    hz).trans ?_
  exact (DFunLike.congr_fun (lift_comp_map_clozelMatrixLieEquiv ψ) (z : VermaGL.glU n)).symm

end Langlands.RealReductive
