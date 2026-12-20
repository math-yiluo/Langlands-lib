import Langlands.Global.HermitianAdelicPlane
import Langlands.Global.HermitianPlaneOrbit
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The rational diagonal of the ambient plane isometry group -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Langlands.Shimura Module
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D]
local notation "V" => ((ι → D) × D × D)
section Linear
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D) (c : ι → D)
/-- The extended pairing as a bilinear map over the base ring. -/
def extendedFrameBilinear : V →ₗ[R] V →ₗ[R] D where
  toFun x := {
    toFun := extendedFramePair σ c x
    map_add' u v := by simp [extendedFramePair,diagonalPair_add_right,mul_add]; abel
    map_smul' r u := by simp [extendedFramePair,diagonalPair,Finset.smul_sum,smul_add] }
  map_add' u v := by
    apply LinearMap.ext
    intro x
    change extendedFramePair σ c (u+v) x = extendedFramePair σ c u x + extendedFramePair σ c v x
    simp [extendedFramePair,diagonalPair_add_left,add_mul]; abel
  map_smul' r u := by
    apply LinearMap.ext
    intro x
    change extendedFramePair σ c (r • u) x = r • extendedFramePair σ c u x
    simp [extendedFramePair,diagonalPair,Finset.smul_sum,smul_add]
end Linear

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
    (S : Type) [CommRing S] [Algebra ℚ S]
local notation "E" => S ⊗[ℚ] D
local notation "W" => ((ι → E) × E × E)
local notation "U" => pairingIsometries ℚ (extendedFramePair θ c)
local notation "p" => (fun i => (1 : S) ⊗ₜ[ℚ] c i)
local notation "f" => extendedFrameTensor (k := ℚ)
local notation "Af" => FiniteAdeles ℚ

/-- Distribute scalar extension over the diagonal block and the two
isotropic coordinates. -/
def planeTensorEquiv : (S ⊗[ℚ] V) ≃ₗ[S] W :=
  (TensorProduct.prodRight ℚ S S (ι → D) (D × D)).trans
    ((TensorProduct.piRight ℚ S S (fun _ : ι => D)).prodCongr (TensorProduct.prodRight ℚ S S D D))

theorem planeTensorEquiv_tmul (s : S) (x : V) : planeTensorEquiv S (s ⊗ₜ[ℚ] x) = f s x := rfl

theorem extendedFramePair_tmul (s t : S) (v w : V) :
    extendedFramePair (θ.baseChange S) p (f s v) (f t w) =
      (s*t) ⊗ₜ[ℚ] extendedFramePair θ c v w := by
  simp [extendedFramePair,diagonalPair,extendedFrameTensor,Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.tmul_add,TensorProduct.tmul_sum]

/-- Isometries of the extended pairing over the scalar algebra. -/
abbrev planeIsometriesOver := pairingIsometries S (extendedFramePair (θ.baseChange S) p)

/-- Conjugate the tensor product automorphism by the coordinate distribution. -/
def planeTensorAction (g : V ≃ₗ[ℚ] V) : W ≃ₗ[S] W :=
  (planeTensorEquiv S).symm.trans ((g.baseChange ℚ S V V).trans (planeTensorEquiv S))

theorem planeTensorAction_tmul (g : V ≃ₗ[ℚ] V) (s : S) (x : V) :
    planeTensorAction S g (f s x) = f s (g x) := by
  rw [← planeTensorEquiv_tmul,planeTensorAction,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The scalar extension of a rational isometry of the whole ambient space. -/
def extendPlaneIsometry : U →* planeIsometriesOver θ c S where
  toFun g := ⟨planeTensorAction S g.val,by
    let P := extendedFrameBilinear (θ.baseChange S) p
    let L := (planeTensorAction S g.val).toLinearMap
    have he : P.compl₁₂ L L = P := by
      apply extendedFrameTensor_ext
      intro s v
      apply extendedFrameTensor_ext
      intro t w
      change extendedFramePair (θ.baseChange S) p (planeTensorAction S g.val (f s v))
        (planeTensorAction S g.val (f t w)) = extendedFramePair (θ.baseChange S) p (f s v) (f t w)
      rw [planeTensorAction_tmul,planeTensorAction_tmul,extendedFramePair_tmul,
        extendedFramePair_tmul,g.property]
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact extendedFrameTensor_ext fun s v => planeTensorAction_tmul S 1 s v
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply extendedFrameTensor_ext
    intro s v
    change planeTensorAction S (g.val * h.val) (f s v) =
      planeTensorAction S g.val (planeTensorAction S h.val (f s v))
    rw [planeTensorAction_tmul,planeTensorAction_tmul,planeTensorAction_tmul]
    rfl

theorem extendPlaneIsometry_tmul (g : U) (s : S) (x : V) :
    (extendPlaneIsometry θ c S g).val (f s x) = f s (g.val x) :=
  planeTensorAction_tmul S g.val s x

/-- The ambient adelic group. -/
abbrev adelicPlaneIsometries := planeIsometriesOver θ c ℝ × planeIsometriesOver θ c Af

/-- Rational isometries acting in both factors. -/
def planeIsometryDiagonal : U →* adelicPlaneIsometries θ c :=
  (extendPlaneIsometry θ c ℝ).prod (extendPlaneIsometry θ c Af)

omit [Fintype ι] in
theorem extendedFrameTensor_injective [Nontrivial S] :
    Function.Injective (extendedFrameTensor (ι := ι) (D := D) (k := ℚ) (1:S)) := by
  have h := Algebra.TensorProduct.includeRight_injective (A := S) (B := D) (algebraMap ℚ S).injective
  intro x y he
  exact Prod.ext (funext fun i => h (congrFun (congrArg Prod.fst he) i))
    (Prod.ext (h (congrArg (fun v => v.2.1) he)) (h (congrArg (fun v => v.2.2) he)))

theorem planeIsometryDiagonal_injective : Function.Injective (planeIsometryDiagonal θ c) := by
  intro x y h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply extendedFrameTensor_injective ℝ
  rw [← extendPlaneIsometry_tmul θ c ℝ x, ← extendPlaneIsometry_tmul θ c ℝ y]
  exact congrArg (fun g => g.1.val (f (1:ℝ) v)) h

variable (b : D)

omit [Fintype ι] in
theorem extendedFrameTensor_planeLevelVector :
    f (1:S) (planeLevelVector (ι := ι) θ b) =
      planeLevelVector (θ.baseChange S) ((1:S) ⊗ₜ[ℚ] b) := by
  simp [extendedFrameTensor,planeLevelVector,← Algebra.TensorProduct.one_def, TensorProduct.tmul_neg]
  rfl

/-- Forget the two stabilizer conditions. -/
def adelicPlaneInclusion : adelicPlaneStabilizer θ c b →* adelicPlaneIsometries θ c :=
  (extendedPlaneStabilizer θ c b ℝ).subtype.prodMap (extendedPlaneStabilizer θ c b Af).subtype

theorem adelicPlaneInclusion_injective : Function.Injective (adelicPlaneInclusion θ c b) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem isPlaneExtension_iff (g : planeVectorStabilizer θ c b)
    (h : extendedPlaneStabilizer θ c b S) : IsPlaneExtension g h ↔
      extendPlaneIsometry θ c S g.val = h.val := by
  constructor
  · intro he
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply extendedFrameTensor_ext
    intro s x
    exact (extendPlaneIsometry_tmul θ c S g.val s x).trans (he s x).symm
  · intro he s x
    rw [← he,extendPlaneIsometry_tmul]

/-- The rational subgroup of the adelic stabilizer is precisely the pullback
of the ambient rational diagonal. -/
theorem comap_planeIsometryDiagonal :
    (planeIsometryDiagonal θ c).range.comap (adelicPlaneInclusion θ c b) = planeDiagonal θ c b := by
  ext g
  constructor
  · rintro ⟨x,hx⟩
    have hr : extendPlaneIsometry θ c ℝ x = g.1.val := congrArg Prod.fst hx
    have hf : extendPlaneIsometry θ c Af x = g.2.val := congrArg Prod.snd hx
    have hv : x ∈ planeVectorStabilizer θ c b := by
      change x.val (planeLevelVector θ b) = planeLevelVector θ b
      apply extendedFrameTensor_injective ℝ
      rw [← extendPlaneIsometry_tmul θ c ℝ x, hr, extendedFrameTensor_planeLevelVector]
      exact g.1.property
    exact ⟨⟨x,hv⟩,(isPlaneExtension_iff θ c ℝ b _ g.1).mpr hr,
      (isPlaneExtension_iff θ c Af b _ g.2).mpr hf⟩
  · rintro ⟨x,hr,hf⟩
    exact ⟨x.val,Prod.ext ((isPlaneExtension_iff θ c ℝ b x g.1).mp hr)
      ((isPlaneExtension_iff θ c Af b x g.2).mp hf)⟩

end Langlands.Global.WeilSiegel
