import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicityCount
import Langlands.Shimura.PEL.HarrisKottwitzFiniteLevelSpectrum
import Langlands.Shimura.PEL.HarrisKottwitzTensorScaleTwist
import Langlands.Representation.Category.ClassInvariants

/-! # Support of Harris multiplicity maps on the Hilbert spectrum -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Archimedean Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.Shimura.LevelHecke Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

/-- The stabilizer and Lie algebra operators on the inverse-scale archimedean tensor factor. -/
def inverseScaleGkOperators (c : ℂ) (i : S.Index) :
    D.archimedeanCentralizer C ⊕ D.complexLieAlgebra → Module.End ℂ (S.tensor i).archimedean :=
  Sum.elim ((S.tensor i).inverseScaleCompactAction χ) ((S.tensor i).inverseScaleLieOperator c)

/-- The two archimedean actions and the finite action on the inverse-scale tensor. -/
def inverseScaleTensorOperators (c : ℂ) (i : S.Index) :
    AutomorphicOperatorIndex D C → Module.End ℂ ((S.tensor i).archimedean ⊗[ℂ] (S.tensor i).finite) :=
  Sum.elim (fun a => (S.inverseScaleGkOperators χ c i a).rTensor (S.tensor i).finite)
    (fun g => (S.finiteAction χ i g).lTensor (S.tensor i).archimedean)

variable (hD : D.IsDivision) (hχ : Continuous χ)
  [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] {c : ℂ}
  (hc : ∀ t : ℝ, (χ⁻¹ (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ) =
    Complex.exp (c * t))

local notation "ε" => inversePositiveScaleCharacter s χ

include hc in
omit [Module.Finite ℚ A] [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
theorem inverseScaleTensor_intertwines (i : S.Index) (a : AutomorphicOperatorIndex D C) :
    (S.tensor i).inverseScaleTensor hD χ hχ ∘ₗ S.inverseScaleTensorOperators χ c i a =
      characterFormOperators D C ε a ∘ₗ (S.tensor i).inverseScaleTensor hD χ hχ := by
  rcases a with (k | X) | g <;> refine LinearMap.ext fun t => ?_
  · exact (S.tensor i).inverseScaleTensor_compact hD χ hχ k t
  · exact (S.tensor i).inverseScaleTensor_lie hD χ hχ hc X t
  · exact (S.tensor i).inverseScaleTensor_finite hD χ hχ g t

omit [Module.Finite ℚ A] [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
private theorem hasNormOneSummandCharacter_of_eigenvector {ω : Z →* ℂˣ} (i : S.Index)
    (x : L₂) (hx : x ∈ S.summand i) (hx0 : x ≠ 0)
    (hω : ∀ (a : Z) (ha : a.val ∈ normOne s),
      D.harrisNormOneRightAction hG ⟨a.val, ha⟩ x = (ω a : ℂ) • x) :
    D.HasNormOneSummandCharacter hG (S.summand i) ω := by
  intro a ha y hy
  let g := ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm a.val)
  let R : Ga →* (L₂ →L[ℂ] L₂) := canonicalL2BoundedRightAction hG
  have hg : g ∈ Subgroup.center Ga := by
    apply ofInfinite_mem_center
    rw [Subgroup.mem_center_iff]
    intro b
    apply D.infiniteAdelicPointsContinuousEquiv.injective
    simp only [map_mul, ContinuousMulEquiv.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp a.property _
  let B := R g - (ω a : ℂ) • ContinuousLinearMap.id ℂ L₂
  let W := S.summand i ⊓ LinearMap.ker B.toLinearMap
  have hW (v : L₂) : v ∈ W ↔ v ∈ S.summand i ∧ R g v = (ω a : ℂ) • v := by
    change (v ∈ S.summand i ∧ B v = 0) ↔ _
    simp only [B, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
  have hWc : IsClosed (W : Set L₂) := (S.irreducible i).1.inter B.isClosed_ker
  have hWi : ∀ b : Ga, ∀ v ∈ W, R b v ∈ W := by
    intro b v hv
    obtain ⟨hvi, hvg⟩ := (hW v).mp hv
    refine (hW _).mpr ⟨(S.irreducible i).2.2.1 b v hvi, ?_⟩
    have hcomm : Commute g b := (Subgroup.mem_center_iff.mp hg b).symm
    have he := congrArg (fun T : L₂ →L[ℂ] L₂ => T v) (hcomm.map R).eq
    change R g (R b v) = R b (R g v) at he
    rw [he, hvg, map_smul]
  have hW0 : W ≠ ⊥ := by
    intro hbot
    have hmem : x ∈ W := (hW x).mpr ⟨hx, hω a ha⟩
    exact hx0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
  have hEq : W = S.summand i :=
    ((S.irreducible i).2.2.2 W inf_le_left hWc hWi).resolve_left hW0
  exact ((hW y).mp (hEq.symm ▸ hy)).2

variable {U : Type} [AddCommGroup U] [Module ℂ U]
  (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)
  (hπa : IsAdmissible π) (hπi : π.IsIrreducible)
  (Q : RealRepresentation.{0, 0, 0, 0} D C)

set_option maxHeartbeats 3600000 in
include hπa hπi in
omit [Module.Finite ℚ A] [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
private theorem finiteEquivalent_of_nonzero_tensorIntertwiner (i : S.Index)
    (f : operatorIntertwiners (realTensorOperators Q π) (S.inverseScaleTensorOperators χ c i))
    (hf : f.val ≠ 0) : Nonempty (π.Equiv (S.finiteAction χ i)) := by
  obtain ⟨ψ, _, hψ, hspan⟩ := exists_intertwiner_line π (S.finiteAction χ i) hπa hπi
    ((isIrreducible_twist_iff _ _).mpr (S.tensor i).finiteIrreducible)
  by_contra h
  have hψ0 : ψ = 0 := not_ne_iff.mp (mt hψ.mp h)
  apply hf
  refine TensorProduct.ext' fun a u => ?_
  rw [LinearMap.zero_apply]
  refine TensorProductSchur.eq_zero_of_forall_rid_lTensor _ fun β => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun α => ?_
  rw [TensorProductSchur.dual_rid_lTensor]
  let T := S.tensor i
  let F : U →ₗ[ℂ] T.finite :=
    (TensorProduct.lid ℂ T.finite).toLinearMap ∘ₗ α.rTensor T.finite ∘ₗ f.val ∘ₗ
      TensorProduct.mk ℂ Q.finitePart.toSubmodule U a
  have hF (g : Gf) : F ∘ₗ π g = S.finiteAction χ i g ∘ₗ F := by
    refine LinearMap.ext fun v => ?_
    let M : T.archimedean ⊗[ℂ] T.finite →ₗ[ℂ] T.finite :=
      (TensorProduct.lid ℂ T.finite).toLinearMap ∘ₗ α.rTensor T.finite
    have hfg := LinearMap.congr_fun
      (mem_operatorIntertwiners_iff_comp.mp f.property (Sum.inr g)) (a ⊗ₜ[ℂ] v)
    change f.val ((π g).lTensor Q.finitePart.toSubmodule (a ⊗ₜ v)) =
      (S.finiteAction χ i g).lTensor T.archimedean (f.val (a ⊗ₜ v)) at hfg
    change M (f.val (a ⊗ₜ π g v)) = S.finiteAction χ i g (M (f.val (a ⊗ₜ v)))
    calc
      _ = M (f.val ((π g).lTensor Q.finitePart.toSubmodule (a ⊗ₜ v))) :=
        congrArg (fun t => M (f.val t)) (LinearMap.lTensor_tmul _ (π g) a v).symm
      _ = M ((S.finiteAction χ i g).lTensor T.archimedean (f.val (a ⊗ₜ v))) :=
        congrArg M hfg
      _ = _ := TensorProductSchur.lid_rTensor_lTensor α (S.finiteAction χ i g)
        (f.val (a ⊗ₜ v))
  obtain ⟨b, hb⟩ := hspan F hF
  change β (F u) = 0
  rw [hb, hψ0, smul_zero, LinearMap.zero_apply, map_zero]

include hD hχ hc hπa hπi in
omit [Module.Finite ℚ A] in
/-- A nonzero multiplicity map into a tensor summand gives the prescribed
norm-one central character and a nonzero fixed space at any level of the source finite type. -/
theorem mem_levelCharacterIndices_of_nonzero_tensorIntertwiner (K : CompactOpenLevel Gf)
    (hfix : fixedVectors π K.subgroup ≠ ⊥) (hQ : HasCentralCharacter s Q.linearAction χ⁻¹)
    (i : S.Index)
    (f : operatorIntertwiners (realTensorOperators Q π) (S.inverseScaleTensorOperators χ c i))
    (hf : f.val ≠ 0) : i ∈ S.levelCharacterIndices χ K := by
  obtain ⟨e⟩ := S.finiteEquivalent_of_nonzero_tensorIntertwiner χ π hπa hπi Q i f hf
  refine ⟨?_, (fixedVectors_ne_bot_iff_of_equiv e K.subgroup).mp hfix⟩
  let Ψ := (S.tensor i).inverseScaleTensor hD χ hχ
  let F := Ψ ∘ₗ f.val
  have hF (a : AutomorphicOperatorIndex D C) :
      F ∘ₗ realTensorOperators Q π a = characterFormOperators D C ε a ∘ₗ F := by
    let P := realTensorOperators Q π a
    let B := S.inverseScaleTensorOperators χ c i a
    let R := characterFormOperators D C ε a
    have hfB : f.val ∘ₗ P = B ∘ₗ f.val := mem_operatorIntertwiners_iff_comp.mp f.property a
    have hΨ : Ψ ∘ₗ B = R ∘ₗ Ψ := S.inverseScaleTensor_intertwines χ hD hχ hc i a
    change F ∘ₗ P = R ∘ₗ F
    calc
      F ∘ₗ P = Ψ ∘ₗ (f.val ∘ₗ P) := LinearMap.comp_assoc _ _ _
      _ = Ψ ∘ₗ (B ∘ₗ f.val) := congrArg (fun m => Ψ ∘ₗ m) hfB
      _ = (Ψ ∘ₗ B) ∘ₗ f.val := (LinearMap.comp_assoc _ _ _).symm
      _ = (R ∘ₗ Ψ) ∘ₗ f.val := congrArg (fun m => m ∘ₗ f.val) hΨ
      _ = R ∘ₗ F := LinearMap.comp_assoc _ _ _
  obtain ⟨t, ht⟩ : ∃ t, f.val t ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let L := D.automorphicScaleTwistToL2 C χ hD hG hχ
  let x := L (Ψ (f.val t))
  have hx : x ∈ S.summand i := by
    let w := (S.tensor i).realization (f.val t)
    change D.automorphicScaleTwistToL2 C χ hD hG hχ ((S.forms i).inverseScaleForms hD χ hχ w) ∈ _
    rw [(S.forms i).automorphicScaleTwistToL2_inverseScaleForms hD χ hχ]
    exact w.property.1
  have hx0 : x ≠ 0 := by
    intro hxz
    apply ht
    have hinj := (D.automorphicScaleTwistToL2_injective C χ hD hG hχ).comp
      ((S.tensor i).inverseScaleTensor_injective hD χ hχ)
    apply hinj
    change L (Ψ (f.val t)) = L (Ψ 0)
    change L (Ψ (f.val t)) = 0 at hxz
    exact hxz.trans ((congrArg L Ψ.map_zero).trans L.map_zero).symm
  refine S.hasNormOneSummandCharacter_of_eigenvector i x hx hx0 fun a ha => ?_
  let k : D.archimedeanCentralizer C := ⟨a.val, mem_archimedeanCentralizer_of_mem_center D C a.val a.property⟩
  have hk : Q.compactAction k = (χ⁻¹ a : ℂ) • LinearMap.id :=
    LinearMap.ext fun u => RealRepresentation.compactAction_center hQ k a rfl u
  have htensor : (Q.compactAction k).rTensor U t = (χ⁻¹ a : ℂ) • t := by
    rw [hk, LinearMap.rTensor_smul, LinearMap.rTensor_id]
    rfl
  have hkt := LinearMap.congr_fun (hF (Sum.inl (Sum.inl k))) t
  change F ((Q.compactAction k).rTensor U t) =
    D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) ε
      (D.positiveRealScalarStabilizer_commute C) k (F t) at hkt
  rw [htensor, map_smul] at hkt
  have he := D.automorphicScaleTwistToL2_compact C χ hD hG hχ k ha (F t)
  rw [← hkt, map_smul] at he
  exact he

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
