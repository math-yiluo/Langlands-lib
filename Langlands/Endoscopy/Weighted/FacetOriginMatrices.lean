import Langlands.Endoscopy.Weighted.FacetOriginLifts
import Langlands.Endoscopy.Weighted.FacetCommonChevalley
import Langlands.Endoscopy.Weighted.FacetOriginPinning
import Langlands.Endoscopy.Weighted.FacetSplitChartBracket
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Common matrix coordinates for two chart origins -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing SplitExistence
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k

section Extension
variable {L L' : Type u} [Field L] [Field L'] [Algebra L L']
  {G : GroupScheme (Spec (CommRingCat.of L))}

local instance originAffineExtension [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap L L')).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap L L'))
  infer_instance

local instance originFiniteExtension [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap L L')).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap L L'))
  infer_instance

private theorem symm_lie [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (v w : Additive (lieKernel G L')) :
    (Lie.kernelBaseChangeLinearEquiv L L' G L').symm ⁅v, w⁆ =
      ⁅(Lie.kernelBaseChangeLinearEquiv L L' G L').symm v,
        (Lie.kernelBaseChangeLinearEquiv L L' G L').symm w⁆ := by
  apply (Lie.kernelBaseChangeLinearEquiv L L' G L').injective
  rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Extension

attribute [local instance] originAffineExtension originFiniteExtension

variable (C : Chart R P) (S : SplitChart R k)

def Chart.vectors : C.L.RootVectors := ⟨C.raw, C.nonzero, C.mem⟩

def SplitChart.vectors : S.L.RootVectors := ⟨S.raw, S.nonzero, S.mem⟩

/-- The base on the second datum with the simple labels of the first chart. -/
def Chart.transportedBase : S.p.rootDatum.Base :=
  C.p.base.map (C.L.datumEquiv S.L)

abbrev Chart.originPin := C.vectors.pin C.p.base
abbrev Chart.originCoords := C.vectors.coords C.p.base
abbrev Chart.residuePin := S.vectors.pin (C.transportedBase S)
abbrev Chart.residueCoords := S.vectors.coords (C.transportedBase S)

theorem Chart.transportedBase_mem (j : S.p.rootIndex) :
    j ∈ (C.transportedBase S).support ↔ (S.L.datumEquiv C.L).indexEquiv j ∈ C.p.base.support := by
  classical
  rw [transportedBase, RootPairing.Base.support_map_eq, Finset.mem_image]
  change (∃ x ∈ C.p.base.support, S.L.index.symm (C.L.index x) = j) ↔
    C.L.index.symm (S.L.index j) ∈ C.p.base.support
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · exact fun h => ⟨_, h, by rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

/-- Two Chevalley groups in the same integral representation, with pinnings
adapted to the two families of chart vectors. -/
structure OriginMatrices where
  common : C.originCoords.CommonChevalley (C.residueCoords S)
  generic : common.left.ChevGroup K
  special : common.right.ChevGroup Ω

namespace OriginMatrices

theorem nonempty : Nonempty (OriginMatrices C S) := by
  let T : C.originCoords.CommonChevalley (C.residueCoords S) :=
    ⟨C.transportedBase_mem S, LeviCoordinates.liftedData C.originPin C.originCoords⟩
  let : Module.Finite ℤ (characterLattice C.originPin.torus) := Module.Finite.equiv C.L.weight
  let : Module.Finite ℤ (characterLattice (C.residuePin S).torus) := Module.Finite.equiv S.L.weight
  obtain ⟨M⟩ := T.left.nonempty_chevGroup K
  obtain ⟨H⟩ := T.right.nonempty_chevGroup Ω
  exact ⟨⟨T, M, H⟩⟩

variable {C S} (T : OriginMatrices C S)

abbrev n := T.common.data.n

def weight (a : Fin T.n) : D.X := C.L.weight.symm (T.common.left.wt a)

/-- The inverse of the conjugation in the chart restores the pinned coordinates. -/
def X : Additive (lieKernel C.G K) →ₗ[K] Matrix (Fin T.n) (Fin T.n) K :=
  (pinnedLieMatrix (p := C.originPin) T.generic).comp
    ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm.toLinearMap.comp (adjoint C.G K C.g⁻¹))

def Z : Additive (lieKernel S.G Ω) →ₗ[Ω] Matrix (Fin T.n) (Fin T.n) Ω :=
  (pinnedLieMatrix (p := C.residuePin S) T.special).comp
    (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).symm.toLinearMap

theorem X_apply (v : Additive (lieKernel C.G K)) : T.X v =
    pinnedLieMatrix (p := C.originPin) T.generic
      ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm (adjoint C.G K C.g⁻¹ v)) := rfl

theorem Z_apply (v : Additive (lieKernel S.G Ω)) : T.Z v =
    pinnedLieMatrix (p := C.residuePin S) T.special
      ((Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).symm v) := rfl

theorem Z_injective : Function.Injective T.Z :=
  (pinnedLieMatrix_injective (p := C.residuePin S) T.special).comp
    (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).symm.injective

theorem X_lie (v w : Additive (lieKernel C.G K)) :
    T.X ⁅v, w⁆ = T.X v * T.X w - T.X w * T.X v := by
  rw [X_apply, Lie.adjoint_lie, symm_lie, pinnedLieMatrix_lie, X_apply, X_apply]

theorem Z_lie (v w : Additive (lieKernel S.G Ω)) :
    T.Z ⁅v, w⁆ = T.Z v * T.Z w - T.Z w * T.Z v := by
  rw [Z_apply, symm_lie, pinnedLieMatrix_lie, Z_apply, Z_apply]

theorem X_root (a : R) : T.X (C.root a) = pinnedLieMatrix (p := C.originPin) T.generic (C.raw a) := by
  rw [X_apply, Chart.root, Chart.adjoint_inv_adjoint, LinearEquiv.symm_apply_apply]

theorem Z_root (a : R) : T.Z (S.root a) =
    pinnedLieMatrix (p := C.residuePin S) T.special (S.raw a) := by
  rw [Z_apply, SplitChart.root, LinearEquiv.symm_apply_apply]

theorem X_toral (v : ToralPoint D K) :
    T.X (C.expand (v, 0)) = Matrix.diagonal (fun a => v (T.weight a)) := by
  obtain ⟨ξ, hξ, hv⟩ := C.toral v
  rw [hv, X_apply, Chart.adjoint_inv_adjoint, LinearEquiv.symm_apply_apply]
  exact pinnedLieMatrix_toral_coords T.generic C.originCoords v ξ hξ

theorem Z_toral (v : ToralPoint D Ω) :
    T.Z (S.expand (v, 0)) = Matrix.diagonal (fun a => v (T.weight a)) := by
  obtain ⟨ξ, hξ, hv⟩ := S.toral v
  rw [hv, Z_apply, LinearEquiv.symm_apply_apply]
  refine (pinnedLieMatrix_toral_coords T.special (C.residueCoords S) v ξ hξ).trans ?_
  exact congrArg Matrix.diagonal (funext fun a => congrArg v (T.common.wt_eq a))

/-- The same integral weight evaluations give the two toral tangent matrices. -/
theorem toral (v : D.X →ₗ[ℤ] O) :
    ∃ m : Matrix (Fin T.n) (Fin T.n) O,
      T.X (C.expand (Chart.toralImage (D := D) (algebraMap O K) v, 0)) =
        m.map (algebraMap O K) ∧
      T.Z (S.expand (Chart.toralImage (D := D) B.integerResidue v, 0)) =
        m.map B.integerResidue := by
  refine ⟨Matrix.diagonal (fun a => v (T.weight a)), ?_, ?_⟩
  · rw [X_toral, Matrix.diagonal_map (map_zero _)]
    rfl
  · rw [Z_toral, Matrix.diagonal_map (map_zero _)]
    rfl

theorem coroot (a : R) : ∃ m : Matrix (Fin T.n) (Fin T.n) O,
    T.X (C.expand (toralCoroot K a, 0)) = m.map (algebraMap O K) ∧
    T.Z (S.expand (toralCoroot Ω a, 0)) = m.map B.integerResidue := by
  refine ⟨Matrix.diagonal (fun i => (D.datum.toLinearMap (T.weight i) (D.datum.coroot a) : O)),
    ?_, ?_⟩
  · rw [X_toral, Matrix.diagonal_map (map_zero _)]
    exact congrArg Matrix.diagonal (funext fun i => by simp [toralCoroot_apply])
  · rw [Z_toral, Matrix.diagonal_map (map_zero _)]
    exact congrArg Matrix.diagonal (funext fun i => by simp [toralCoroot_apply])

/-- The first divided powers with matching labels have a common integral lift. -/
theorem firstPower (j : C.p.rootIndex) (j' : S.p.rootIndex) (h : C.L.index j = S.L.index j') :
    ∃ m : Matrix (Fin T.n) (Fin T.n) O,
      T.common.left.eF (F := K) j = m.map (algebraMap O K) ∧
      T.common.right.eF (F := Ω) j' = m.map B.integerResidue := by
  refine ⟨(T.common.left.e j 1).map (Int.castRingHom O), ?_, ?_⟩
  · ext a b
    simp [ChevalleyData.eF]
  · have he : T.common.left.e j = T.common.right.e j' := T.common.e_eq h
    rw [he]
    ext a b
    simp [ChevalleyData.eF]

/-- In the chosen pinnings, the simple roots have the first divided powers as matrices. -/
theorem simple (a : C.p.base.support) :
    ∃ m : Matrix (Fin T.n) (Fin T.n) O,
      T.X (C.root (C.L.index a.val)) = m.map (algebraMap O K) ∧
      T.Z (S.root (C.L.index a.val)) = m.map B.integerResidue := by
  let j := (C.L.datumEquiv S.L).indexEquiv a.val
  have hj : S.L.index j = C.L.index a.val := C.L.datumEquiv_index S.L a.val
  have hj' : j ∈ (C.transportedBase S).support := by
    rw [C.transportedBase_mem]
    change C.L.index.symm (S.L.index j) ∈ C.p.base.support
    rw [hj, Equiv.symm_apply_apply]
    exact a.property
  obtain ⟨m, hm, hm'⟩ := T.firstPower a.val j hj.symm
  refine ⟨m, ?_, ?_⟩
  · rw [T.X_root, ← hm]
    have hv : C.originPin.pinning.rootVector a = C.raw (C.L.index a.val) :=
      C.vectors.rootVector C.p.base a
    rw [← hv]
    exact lieMat_rootVector (p := C.originPin) T.generic a
  · rw [← hj, T.Z_root, ← hm']
    have hv : (C.residuePin S).pinning.rootVector ⟨j, hj'⟩ = S.raw (S.L.index j) :=
      S.vectors.rootVector (C.transportedBase S) ⟨j, hj'⟩
    rw [← hv]
    exact lieMat_rootVector (p := C.residuePin S) T.special ⟨j, hj'⟩

/-- Every pair of root vectors with the same label lies on corresponding matrix lines. -/
theorem rootLine (a : R) :
    ∃ (m : Matrix (Fin T.n) (Fin T.n) O) (r : K) (s : Ω),
      T.X (C.root a) = r • m.map (algebraMap O K) ∧
      T.Z (S.root a) = s • m.map B.integerResidue := by
  let j := C.L.index.symm a
  let j' := S.L.index.symm a
  have hj : C.L.index j = a := C.L.index.apply_symm_apply _
  have hj' : S.L.index j' = a := S.L.index.apply_symm_apply _
  obtain ⟨m, hm, hm'⟩ := T.firstPower j j' (hj.trans hj'.symm)
  have hC : C.raw a ∈ weightSpace C.p.toSplitPinning.inclusion (C.p.toSplitPinning.rootDatum.root j) := by
    rw [← C.L.root, hj]
    exact C.mem a
  have hS : S.raw a ∈ weightSpace S.p.toSplitPinning.inclusion (S.p.toSplitPinning.rootDatum.root j') := by
    rw [← S.L.root, hj']
    exact S.mem a
  obtain ⟨r, -, hr⟩ := pinnedLieMatrix_root (p := C.originPin) T.generic j _ hC (C.nonzero a)
  obtain ⟨s, -, hs⟩ := pinnedLieMatrix_root (p := C.residuePin S) T.special j' _ hS (S.nonzero a)
  refine ⟨m, r, s, ?_, ?_⟩
  · rw [T.X_root, hr, hm]
  · rw [T.Z_root, hs, hm']

end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
