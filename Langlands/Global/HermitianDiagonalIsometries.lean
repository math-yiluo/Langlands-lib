import Langlands.Global.HermitianPlaneProjection

/-! # Adelic isometries of a rational diagonal form -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D]
local notation "V" => (ι → D)
local notation "Af" => FiniteAdeles ℚ
section Linear
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D) (c : ι → D)
/-- The diagonal pairing as a bilinear map over the scalar ring. -/
def diagonalBilinear : V →ₗ[R] V →ₗ[R] D where
  toFun x := {
    toFun := diagonalPair σ c x
    map_add' := diagonalPair_add_right σ c x
    map_smul' r u := by simp [diagonalPair,Finset.smul_sum] }
  map_add' u v := LinearMap.ext (diagonalPair_add_left σ c u v)
  map_smul' r u := by
    apply LinearMap.ext
    intro x
    change diagonalPair σ c (r • u) x = r • diagonalPair σ c u x
    simp [diagonalPair,Finset.smul_sum]
end Linear

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "U" => pairingIsometries ℚ (diagonalPair θ c)
section Extension
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "E" => S ⊗[ℚ] D
local notation "W" => (ι → E)
local notation "p" => (fun i => (1 : S) ⊗ₜ[ℚ] c i)

/-- Scalar extension distributed over the coordinates. -/
def diagonalTensorEquiv : (S ⊗[ℚ] V) ≃ₗ[S] W := TensorProduct.piRight ℚ S S (fun _ : ι => D)

theorem diagonalTensorEquiv_tmul (s : S) (v : V) :
    diagonalTensorEquiv S (s ⊗ₜ[ℚ] v) = fun i => s ⊗ₜ[ℚ] v i := rfl

theorem diagonalTensor_ext {Y : Type} [AddCommGroup Y] [Module S Y]
    [Module ℚ Y] [IsScalarTower ℚ S Y] {f g : W →ₗ[S] Y}
    (h : ∀ (s : S) (v : V), f (fun i => s ⊗ₜ[ℚ] v i) = g (fun i => s ⊗ₜ[ℚ] v i)) : f = g := by
  let e := diagonalTensorEquiv (ι := ι) (D := D) S
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := TensorProduct.AlgebraTensorModule.ext h
  exact LinearMap.ext fun x => by
    obtain ⟨y,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he y

theorem diagonalPair_tmul (s t : S) (v w : V) :
    diagonalPair (θ.baseChange S) p (fun i => s ⊗ₜ[ℚ] v i) (fun i => t ⊗ₜ[ℚ] w i) =
      (s*t) ⊗ₜ[ℚ] diagonalPair θ c v w := by
  simp [diagonalPair,Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.tmul_sum]

/-- Isometries preserving the full algebra-valued diagonal form. -/
abbrev diagonalIsometriesOver := pairingIsometries S (diagonalPair (θ.baseChange S) p)

/-- An automorphism in distributed scalar extension coordinates. -/
def diagonalTensorAction (g : V ≃ₗ[ℚ] V) : W ≃ₗ[S] W :=
  (diagonalTensorEquiv S).symm.trans ((g.baseChange ℚ S V V).trans (diagonalTensorEquiv S))

theorem diagonalTensorAction_tmul (g : V ≃ₗ[ℚ] V) (s : S) (x : V) :
    diagonalTensorAction S g (fun i => s ⊗ₜ[ℚ] x i) = fun i => s ⊗ₜ[ℚ] g x i := by
  change diagonalTensorAction S g (diagonalTensorEquiv S (s ⊗ₜ[ℚ] x)) = _
  rw [diagonalTensorAction, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- Extend a rational isometry to the scalar algebra. -/
def extendDiagonalIsometry : U →* diagonalIsometriesOver θ c S where
  toFun g := ⟨diagonalTensorAction S g.val,by
    let P := diagonalBilinear (θ.baseChange S) p
    let L := (diagonalTensorAction S g.val).toLinearMap
    have he : P.compl₁₂ L L = P := by
      apply diagonalTensor_ext S
      intro s v
      apply diagonalTensor_ext S
      intro t w
      change diagonalPair (θ.baseChange S) p (diagonalTensorAction S g.val (fun i => s ⊗ₜ[ℚ] v i))
        (diagonalTensorAction S g.val (fun i => t ⊗ₜ[ℚ] w i)) =
        diagonalPair (θ.baseChange S) p (fun i => s ⊗ₜ[ℚ] v i) (fun i => t ⊗ₜ[ℚ] w i)
      rw [diagonalTensorAction_tmul,diagonalTensorAction_tmul,diagonalPair_tmul,
        diagonalPair_tmul,g.property]
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact diagonalTensor_ext S fun s v => diagonalTensorAction_tmul S 1 s v
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply diagonalTensor_ext S
    intro s v
    change diagonalTensorAction S (g.val * h.val) (fun i => s ⊗ₜ[ℚ] v i) =
      diagonalTensorAction S g.val (diagonalTensorAction S h.val (fun i => s ⊗ₜ[ℚ] v i))
    rw [diagonalTensorAction_tmul,diagonalTensorAction_tmul,diagonalTensorAction_tmul]
    rfl

theorem extendDiagonalIsometry_tmul (g : U) (s : S) (x : V) :
    (extendDiagonalIsometry θ c S g).val (fun i => s ⊗ₜ[ℚ] x i) = fun i => s ⊗ₜ[ℚ] g.val x i :=
  diagonalTensorAction_tmul S g.val s x

variable [Module.Finite ℚ D] [TopologicalSpace S] [IsTopologicalRing S]
private local instance : TopologicalSpace E := moduleTopology S E
private local instance : IsModuleTopology S E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S E
private local instance [T2Space S] : T2Space E := (planeCoefficientCoordinates (D := D) S).symm.t2Space

theorem diagonalIsometriesOver_locallyCompact [T2Space S] [LocallyCompactSpace S] :
    LocallyCompactSpace (diagonalIsometriesOver θ c S) :=
  pairingIsometry_locallyCompactSpace S _ (IsModuleTopology.continuous_bilinear_of_finite_left
    (diagonalBilinear (θ.baseChange S) p))
end Extension

/-- Product of isometries at infinity and over the finite adeles. -/
abbrev adelicDiagonalIsometries := diagonalIsometriesOver θ c ℝ × diagonalIsometriesOver θ c Af

/-- Simultaneously extend the same rational isometry at both factors. -/
def diagonalIsometryDiagonal : U →* adelicDiagonalIsometries θ c :=
  (extendDiagonalIsometry θ c ℝ).prod (extendDiagonalIsometry θ c Af)

/-- Underlying adelic vector space for the diagonal form. -/
abbrev adelicDiagonalSpace (ι D : Type) [Ring D] [Algebra ℚ D] :=
  (ι → ℝ ⊗[ℚ] D) × (ι → Af ⊗[ℚ] D)

local notation "Z" => adelicDiagonalSpace ι D
local notation "G" => adelicDiagonalIsometries θ c
local notation "j" => diagonalIsometryDiagonal θ c
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩

/-- Embed rational vectors at both factors. -/
def diagonalVector : V →+ Z where
  toFun x := (fun i => (1:ℝ) ⊗ₜ[ℚ] x i, fun i => (1:Af) ⊗ₜ[ℚ] x i)
  map_zero' := by simp [Pi.zero_def]
  map_add' x y := by simp [TensorProduct.tmul_add,Pi.add_def]

omit [Fintype ι] in
theorem diagonalVector_injective : Function.Injective (diagonalVector (ι := ι) (D := D)) := by
  intro x y he
  exact funext fun i => Algebra.TensorProduct.includeRight_injective («A» := ℝ) (B := D)
    (algebraMap ℚ ℝ).injective (congrFun (congrArg Prod.fst he) i)

/-- Evaluate the two isometries on adelic vectors. -/
def diagonalApply (g : G) (x : Z) : Z := (g.1.val x.1,g.2.val x.2)

theorem diagonalApply_diagonal (g : U) (x : V) :
    diagonalApply θ c (j g) (diagonalVector x) = diagonalVector (g.val x) :=
  Prod.ext (extendDiagonalIsometry_tmul θ c ℝ g 1 x) (extendDiagonalIsometry_tmul θ c Af g 1 x)

theorem continuous_diagonalApply (x : Z) : Continuous fun g : G => diagonalApply θ c g x := by
  let := IsModuleTopology.isTopologicalAddGroup ℝ A
  let := IsModuleTopology.isTopologicalAddGroup Af F
  exact ((continuous_pairingIsometry_eval ℝ _ x.1).comp continuous_fst).prodMk
    ((continuous_pairingIsometry_eval Af _ x.2).comp continuous_snd)

variable [Module.Finite ℚ D]

theorem discrete_diagonalVector : DiscreteTopology (diagonalVector (ι := ι) (D := D)).range := by
  have := discrete_planeVectorLattice (ι := ι) (D := D)
  let f : Z → adelicPlaneSpace ι D := fun x => ((x.1,0,0),x.2,0,0)
  have hc : Continuous f := by unfold f; fun_prop
  have h (x : (diagonalVector (ι := ι) (D := D)).range) : f x.val ∈ planeVectorLattice ι D := by
    obtain ⟨_,y,rfl⟩ := x
    exact ⟨(y,0,0),by simp [planeVectorDiagonal,extendedFrameTensor,f,diagonalVector]⟩
  refine DiscreteTopology.of_continuous_injective
    (f := fun x => (⟨_,h x⟩ : planeVectorLattice ι D)) ((hc.comp continuous_subtype_val).subtype_mk _) ?_
  intro x y he
  exact Subtype.ext (congrArg (fun z : planeVectorLattice ι D => (z.val.1.1,z.val.2.1)) he)

/-- A rational isometry is determined by its values on a finite basis of lattice vectors. -/
theorem isDiscrete_diagonalIsometryDiagonal : IsDiscrete ((j).range : Set G) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  let e := finBasis ℚ V
  let m := finrank ℚ V
  have := discrete_diagonalVector (ι := ι) (D := D)
  have hc (γ : (j).range) (i : Fin m) :
      diagonalApply θ c γ.val (diagonalVector (e i)) ∈ (diagonalVector (ι := ι) (D := D)).range := by
    obtain ⟨_,g,rfl⟩ := γ
    rw [diagonalApply_diagonal]
    exact ⟨_,rfl⟩
  let φ : (j).range → Fin m → (diagonalVector (ι := ι) (D := D)).range := fun γ i => ⟨_,hc γ i⟩
  apply DiscreteTopology.of_continuous_injective (f := φ)
  · exact continuous_pi fun i => ((continuous_diagonalApply θ c
      (diagonalVector (e i))).comp continuous_subtype_val).subtype_mk _
  · rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ he
    apply Subtype.ext
    apply congrArg j
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply e.ext
    intro i
    have he' : diagonalApply θ c (j g) (diagonalVector (e i)) =
        diagonalApply θ c (j h) (diagonalVector (e i)) := congrArg (fun z => (z i).val) he
    rw [diagonalApply_diagonal,diagonalApply_diagonal] at he'
    exact diagonalVector_injective he'

end Langlands.Global.WeilSiegel
