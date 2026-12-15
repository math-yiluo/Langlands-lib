import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountSpace

/-! # Single-block pair modules of fixed exterior counts -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive HarishChandraPair
open Langlands.GeneralLinear LeviTensor TranslationFrame Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open scoped TensorProduct Matrix.Norms.Operator _root_.Topology
open Filter
open private translationFrechet from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
open private TranslationFrame.curve_eq from Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrameDerivative
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (i : Fin B.length) (u : TranslationFrame N) (d m : ℕ) (c : ℕ × ℕ)
local notation "W" => realDiagonalCountSpace B i u d m c
local notation "n" => B.size i
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "R" => glReal n
local notation "D" => translationFrechet d m u.perm u.invol
local notation "J" => MonoidHom.mulSingle (f := fun j => Langlands.GeneralLinear (B.size j) ℝ) i

private def countAction : G →* (↥(W) →L[ℂ] ↥(W)) where
  toFun g := ((D).action (B.leviEmbedding ℝ (J g))).restrict
    (realDiagonalCountSpace_action B i u d m c (J g))
  map_one' := by
    ext x : 1
    apply Subtype.ext
    change (D).action (B.leviEmbedding ℝ (J 1)) x.val = x.val
    rw [map_one,map_one,map_one]; rfl
  map_mul' g h := by
    ext x : 1
    apply Subtype.ext
    change (D).action (B.leviEmbedding ℝ (J (g*h))) x.val =
      (D).action (B.leviEmbedding ℝ (J g)) ((D).action (B.leviEmbedding ℝ (J h)) x.val)
    rw [map_mul,map_mul,map_mul]; rfl

private abbrev countFrechet : FrechetRepresentation G where
  Space := ↥(W)
  locallyConvexSpace := by
    have he : (Module.restrictScalars ℝ ℂ ↥(W) : Module ℝ ↥(W)) = (inferInstance : Module ℝ ↥(W)) := by
      refine Module.ext' _ _ fun r f => ?_
      apply Subtype.ext
      funext j
      change (r : ℂ) * f.val j = r • f.val j
      rw [Complex.real_smul]
    rw [he]
    exact NormedSpace.toLocallyConvexSpace
  action := countAction B i u d m c
  continuous_action := by
    have hj : Continuous fun g : G => B.leviEmbedding ℝ (J g) :=
      (B.leviEmbeddingContinuous ℝ).continuous.comp (continuous_mulSingle (A := fun j => Langlands.GeneralLinear (B.size j) ℝ) i)
    exact (((D).continuous_action).comp ((hj.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

local notation "P" => countFrechet B i u d m c

private theorem countHC : harishChandraSpace R P = ⊤ := by
  let π := P
  let : FiniteDimensional ℂ π.Space := inferInstanceAs (FiniteDimensional ℂ ↥(W))
  rw [eq_top_iff]
  intro v _
  have hK : v ∈ kFiniteVectors π.linearRepresentation (R).maximalCompact :=
    (mem_kFiniteVectors_iff _ _ v).2 inferInstance
  have hAdm : IsAdmissibleLC π.action (R).maximalCompact := fun _ _ _ => inferInstance
  exact ⟨hK,kFiniteVectors_le_smoothVectorsFrechet _ _ hAdm hK⟩

private def countEquiv : harishChandraSpace R P ≃ₗ[ℂ] ↥(W) :=
  LinearEquiv.ofTop _ (countHC B i u d m c)

/-- The action of a single block on the subspace with specified exterior counts. -/
abbrev realDiagonalCountModule : HarishChandraPair.ModuleRep (R).harishChandraPair where
  Space := ↥(W)
  groupAction := (P).linearRepresentation.comp (R).maximalCompact.subtype
  lieAction := transportLie (countEquiv B i u d m c) (harishChandraLieAction R P)
  isGKModule := by
    let e := countEquiv B i u d m c
    let π := P
    have h := isGKModule_transport _ (isGKModule_harishChandra R π) e
    have hK : Langlands.Clifford.transportRep e (harishChandraKAction R π) =
        π.linearRepresentation.comp (R).maximalCompact.subtype := by
      ext k v : 2
      rfl
    rw [hK] at h
    exact h

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem realDiagonalAmbientDirection_real (a : Mat) :
    realDiagonalAmbientDirection B i (realBlockDirection a) = realBlockDirection (blockLieEmbedding B i a) := by
  apply (realOrdinaryLieProduct N).injective
  change (realOrdinaryLieProduct N) ((realOrdinaryLieProduct N).symm (blockMatrixInclusion B
    (realDiagonalBlockDirection B i (realBlockDirection a)))) = _
  rw [LieEquiv.apply_symm_apply]
  funext j
  change blockMatrixInclusion B _ j = realOrdinaryLieMatrix N (realBlockDirection _)
  rw [blockMatrixInclusion_apply,blockLieEmbedding_eq_blockLieMatrix,blockLieMatrix,realBlockDirection,realBlockDirection,
    realOrdinaryLieMatrix_tmul,one_smul]
  ext x y
  obtain ⟨⟨p,v⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨q,w⟩,rfl⟩ := B.indexEquiv.surjective y
  simp only [Matrix.map_apply,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  by_cases hpq : p = q
  · subst q
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    change matrixFactorLieInclusion (blockRanks B Unit) ((),i)
      (realOrdinaryLieMatrix n (realBlockDirection a)) (j,p) v w = _
    rw [matrixFactorLieInclusion_apply,realBlockDirection,realOrdinaryLieMatrix_tmul,one_smul]
    cases j
    by_cases hp : p = i
    · subst p; rw [Pi.single_eq_same,Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne (by simp [hp]),Pi.single_eq_of_ne hp,Matrix.zero_apply,Matrix.zero_apply,Complex.ofReal_zero]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hpq,Matrix.blockDiagonal'_apply_ne _ _ _ hpq,Complex.ofReal_zero]

local notation "E" => realDiagonalCountModule B i u d m c

private theorem count_derivative (a : Mat) (x : W) :
    u.derivative d m (blockLieEmbedding B i a) x.val =
      (W).subtype ((E).lieAction (realBlockDirection a) x) := by
  let X : (R).lieAlgebra := ⟨a, by rw [(generalLinearStructure _).1.2.2.2]; trivial⟩
  let e := countEquiv B i u d m c
  have h := hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth (e.symm x).2) X
  have h' := u.slope d m (blockLieEmbedding B i a) x.val
  have hc (t : ℝ) : expCurve ℝ a t = (R).exp (t • X) := TranslationFrame.curve_eq X t
  simp only [expCurve_blockLieEmbedding,hc] at h'
  change _ = (W).subtype (e (harishChandraLieAction R P ((1 : ℂ) ⊗ₜ[ℝ] X) (e.symm x)))
  rw [harishChandraLieAction_tmul,one_smul]
  apply tendsto_nhds_unique h'
  exact ((continuous_subtype_val (p := fun x => x ∈ W)).tendsto _).comp h

/-- The inclusion of the fixed-count pair module respects the full complexified
Lie action of its block. -/
def RealDiagonalCountModuleStatement : Prop :=
  ∀ X y, (u.pair d m).lieAction (realDiagonalAmbientDirection B i X) ((W).subtype y) =
    (W).subtype ((E).lieAction X y)

theorem realDiagonalCountModule_action : RealDiagonalCountModuleStatement B i u d m c := by
  intro X y
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add,LinearMap.add_apply,hX,hY]
  | tmul z x =>
    have he : z ⊗ₜ[ℝ] x = z • realBlockDirection x.val := by
      rw [realBlockDirection,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,realDiagonalAmbientDirection_real,map_smul,LinearMap.smul_apply,map_smul,
      LinearMap.smul_apply,map_smul]
    exact congrArg (z • ·) (count_derivative B i u d m c x.val y)

open UniversalEnvelopingAlgebra

/-- The spectral estimate on a single block tensor for a prescribed pair of counts. -/
def RealDiagonalTensorSpectrum {l : ℕ} (π : Block ℝ l) (s : ℂ)
    (C : ModuleRep.{0,0,0} (glReal l).harishChandraPair) (r m : ℕ) (b t : ℝ)
    (c : ℕ × ℕ) (pad : Multiset ℝ) : Prop :=
  ∀ a : Fin l → ℂ, (∀ z : (glReal l).envelopingCenter,
    (∀ y, lift ℂ (lieTensorRepresentation (realBlockPairModule π).lieAction C.lieAction) z.val y = 0) →
    realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) a z = 0) →
  RealDiagonalWeightSpectrum r m b t c.1 c.2 ((realDiagonalShiftedSupport a s).map Complex.re + pad)

theorem realDiagonalBlockTest_of_spectrum (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (r : ℕ) (b t : ℝ) (pad : Multiset ℝ)
    (h : ∀ c, RealDiagonalTensorSpectrum (π i) (s i) (realDiagonalCountModule B i u d m c) r m b t c pad) :
    RealDiagonalBlockTest π s u d m i r b t pad := by
  intro x
  let j := realDiagonalCounts B i x
  refine ⟨realDiagonalCountModule B i u d m j, (realDiagonalCountSpace B i u d m j).subtype,
    realDiagonalCountModule_action B i u d m j, ?_, h j⟩
  exact ⟨⟨_,(realDiagonalCountSpace_mem B i u d m j x).mpr rfl⟩,rfl⟩

#check RealDiagonalTensorSpectrum
#check RealDiagonalCountModuleStatement
end Langlands.NormalizedIntertwining.Archimedean
