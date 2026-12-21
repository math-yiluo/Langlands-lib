import Langlands.Global.HermitianDiagonalStabilizer

/-! # Transporting finite covolume through a hyperbolic splitting -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

section Conjugation
variable {R X Y A : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] {P : X → X → A} {Q : Y → Y → A}
  (e : X ≃ₗ[R] Y) (he : ∀ x y, Q (e x) (e y) = P x y)
local notation "U" => pairingIsometries R P
local notation "G" => pairingIsometries R Q

/-- Conjugation along a pairing-preserving linear equivalence. -/
def pairingIsometryCongr (he : ∀ x y, Q (e x) (e y) = P x y) : U ≃* G where
  toFun g := ⟨(e.symm.trans g.val).trans e,fun x y => by
    change Q (e (g.val (e.symm x))) (e (g.val (e.symm y))) = _
    rw [he,g.property,← he,e.apply_symm_apply,e.apply_symm_apply]⟩
  invFun g := ⟨(e.trans g.val).trans e.symm,fun x y => by
    change P (e.symm (g.val (e x))) (e.symm (g.val (e y))) = _
    rw [← he,e.apply_symm_apply,e.apply_symm_apply,g.property,he]⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e.symm (e (g.val (e.symm (e x)))) = g.val x
    simp
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e (e.symm (g.val (e (e.symm x)))) = g.val x
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change e (g.val (h.val (e.symm x))) = e (g.val (e.symm (e (h.val (e.symm x)))))
    rw [e.symm_apply_apply]

theorem pairingIsometryCongr_apply (g : U) (x : X) :
    (pairingIsometryCongr e he g).val (e x) = e (g.val x) := by
  change e (g.val (e.symm (e x))) = _
  rw [e.symm_apply_apply]

variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Free R X] [Module.Finite R X]
    [Module.Free R Y] [Module.Finite R Y]

/-- The isomorphism for the general linear group topologies. -/
def pairingIsometryCongrHomeomorph (he : ∀ x y, Q (e x) (e y) = P x y) : U ≃ₜ* G := by
  let : TopologicalSpace X := moduleTopology R X
  let : IsModuleTopology R X := ⟨rfl⟩
  let : TopologicalSpace Y := moduleTopology R Y
  let : IsModuleTopology R Y := ⟨rfl⟩
  let : ContinuousAdd X := IsModuleTopology.toContinuousAdd R X
  let : ContinuousAdd Y := IsModuleTopology.toContinuousAdd R Y
  let f := pairingIsometryCongr e he
  refine ⟨f,continuous_pairingIsometry_hom R Q f.toMonoidHom ?_,
    continuous_pairingIsometry_hom R P f.symm.toMonoidHom ?_⟩
  · intro y
    exact (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp
      (continuous_pairingIsometry_eval R P (e.symm y))
  · intro x
    exact (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).comp
      (continuous_pairingIsometry_eval R Q (e x))
end Conjugation

variable {ι κ D : Type} [Fintype ι] [Fintype κ] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D) (d : κ → D)
    (e : ((κ → D) × D × D) ≃ₗ[ℚ] (ι → D))
    (he : ∀ x y, diagonalPair θ c (e x) (e y) = extendedFramePair θ d x y)
local notation "V" => ((κ → D) × D × D)
local notation "Af" => FiniteAdeles ℚ
local notation "U" => pairingIsometries ℚ (extendedFramePair θ d)
section Scalar
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "T" => S ⊗[ℚ] D
local notation "p" => (fun i => (1:S) ⊗ₜ[ℚ] c i)
local notation "q" => (fun i => (1:S) ⊗ₜ[ℚ] d i)
local notation "f" => extendedFrameTensor (k := ℚ)

/-- The splitting isomorphism after scalar extension, in distributed coordinates. -/
def hyperbolicSplittingOver : ((κ → T) × T × T) ≃ₗ[S] (ι → T) :=
  (planeTensorEquiv S).symm.trans ((e.baseChange ℚ S V (ι → D)).trans (diagonalTensorEquiv S))

local notation "E" => hyperbolicSplittingOver e S

theorem hyperbolicSplittingOver_tmul (s : S) (x : V) :
    E (f s x) = fun i => s ⊗ₜ[ℚ] e x i := by
  change E (planeTensorEquiv S (s ⊗ₜ[ℚ] x)) = _
  rw [hyperbolicSplittingOver,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

include he in
theorem hyperbolicSplittingOver_pair (x y : (κ → T) × T × T) :
    diagonalPair (θ.baseChange S) p (E x) (E y) = extendedFramePair (θ.baseChange S) q x y := by
  let P := diagonalBilinear (θ.baseChange S) p
  let Q := extendedFrameBilinear (θ.baseChange S) q
  have h : P.compl₁₂ (E).toLinearMap (E).toLinearMap = Q := by
    apply extendedFrameTensor_ext
    intro s v
    apply extendedFrameTensor_ext
    intro t w
    change diagonalPair (θ.baseChange S) p (E (f s v)) (E (f t w)) =
      extendedFramePair (θ.baseChange S) q (f s v) (f t w)
    rw [hyperbolicSplittingOver_tmul,hyperbolicSplittingOver_tmul,diagonalPair_tmul,
      extendedFramePair_tmul,he]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

local notation "hE" => hyperbolicSplittingOver_pair θ c d e he S

theorem pairingIsometryCongr_extendPlaneIsometry (g : U) :
    pairingIsometryCongr E hE (extendPlaneIsometry θ d S g) =
      extendDiagonalIsometry θ c S (pairingIsometryCongr e he g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply diagonalTensor_ext S
  intro s x
  obtain ⟨v,rfl⟩ := e.surjective x
  change (pairingIsometryCongr E hE (extendPlaneIsometry θ d S g)).val
    (fun i => s ⊗ₜ[ℚ] e v i) = (extendDiagonalIsometry θ c S (pairingIsometryCongr e he g)).val
    (fun i => s ⊗ₜ[ℚ] e v i)
  rw [extendDiagonalIsometry_tmul,pairingIsometryCongr_apply,← hyperbolicSplittingOver_tmul,
    pairingIsometryCongr_apply,extendPlaneIsometry_tmul,hyperbolicSplittingOver_tmul]
end Scalar

variable [Module.Finite ℚ D]

/-- Conjugation by the splitting in the two adelic factors. -/
def adelicHyperbolicSplitting (he : ∀ x y, diagonalPair θ c (e x) (e y) =
    extendedFramePair θ d x y) : adelicPlaneIsometries θ d ≃ₜ* adelicDiagonalIsometries θ c := by
  let r := pairingIsometryCongrHomeomorph (hyperbolicSplittingOver e ℝ)
    (hyperbolicSplittingOver_pair θ c d e he ℝ)
  let a := pairingIsometryCongrHomeomorph (hyperbolicSplittingOver e Af)
    (hyperbolicSplittingOver_pair θ c d e he Af)
  exact ⟨r.toMulEquiv.prodCongr a.toMulEquiv,r.continuous.prodMap a.continuous,
    r.symm.continuous.prodMap a.symm.continuous⟩

theorem map_planeIsometryDiagonal_splitting :
    (planeIsometryDiagonal θ d).range.map (adelicHyperbolicSplitting θ c d e he).toMonoidHom =
      (diagonalIsometryDiagonal θ c).range := by
  have h (g : U) : (adelicHyperbolicSplitting θ c d e he).toMonoidHom
      (planeIsometryDiagonal θ d g) = diagonalIsometryDiagonal θ c (pairingIsometryCongr e he g) :=
    Prod.ext (pairingIsometryCongr_extendPlaneIsometry θ c d e he ℝ g)
      (pairingIsometryCongr_extendPlaneIsometry θ c d e he Af g)
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (pairingIsometryCongr e he).surjective x
    exact ⟨_,⟨y,rfl⟩,h y⟩

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] planeIsometriesOver_locallyCompact

include he in
theorem hasFiniteHaarDomain_diagonal_of_plane
    (hf : HasFiniteHaarDomain (planeIsometryDiagonal θ d).range) :
    HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range :=
  hf.map (adelicHyperbolicSplitting θ c d e he) (map_planeIsometryDiagonal_splitting θ c d e he)

end Langlands.Global.WeilSiegel
