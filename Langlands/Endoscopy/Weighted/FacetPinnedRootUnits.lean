import Langlands.Endoscopy.Weighted.FacetPinnedMatrixExtension
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof

/-! # Unit factors of chart roots in a descended pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable IsLocalRing SplitExistence LeviCoordinates
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel
open scoped Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k} {w : Words W} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k

attribute [local instance] originAffineExtension originFiniteExtension rootsFinite

namespace OriginMatrices

variable (T : OriginMatrices C S)

private theorem residue_root_line (a : R) :
    ∃ d : Ω, T.Z (S.root a) = d • T.common.right.eF (F := Ω) (S.L.index.symm a) := by
  have h : S.raw a ∈ weightSpace S.p.toSplitPinning.inclusion
      (S.p.toSplitPinning.rootDatum.root (S.L.index.symm a)) := by
    rw [← S.L.root, Equiv.apply_symm_apply]
    exact S.mem a
  obtain ⟨d, -, hd⟩ := pinnedLieMatrix_root (p := C.residuePin S)
    T.special _ _ h (S.nonzero a)
  exact ⟨d, (T.Z_root a).trans hd⟩

/-- A Lie matrix representation agreeing with the chart pinning on the
simple vectors and the coroots is normalized by units on every root line. -/
theorem ord_root_coeff (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hS : S.NormalizedBy w)
    (X : Additive (lieKernel C.G K) →ₗ[K] Matrix (Fin T.n) (Fin T.n) K)
    (hx : ∀ v w, X ⁅v, w⁆ = X v * X w - X w * X v)
    (ht : ∀ a : R, X (C.expand (toralCoroot K a, 0)) = T.X (C.expand (toralCoroot K a, 0)))
    (hs : ∀ j : C.p.base.support, X (C.root (C.L.index j.val)) =
      T.common.left.eF (F := K) j.val)
    (c : R → K) (hc : ∀ a, X (C.root a) = c a • T.common.left.eF (F := K) (C.L.index.symm a))
    (a : R) : algebraicExtensionAddValuation F K (c a) = 0 := by
  have pair (b : R) : CommonMatrix B (T.common.left.eF (F := K) (C.L.index.symm b))
      (T.common.right.eF (F := Ω) (S.L.index.symm b)) := by
    obtain ⟨m, hm, hm'⟩ := T.firstPower (C.L.index.symm b) (S.L.index.symm b)
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact ⟨m, hm.symm, hm'.symm⟩
  obtain ⟨d, hd⟩ := T.residue_root_line a
  apply (pair a).ord_eq_zero_of_smul (d := d)
  · rw [← hc, ← hd]
    refine rootMatrixPropagation hp hr hC hS X T.Z T.Z_injective hx T.Z_lie ?_ ?_ ?_ a
    · intro b
      obtain ⟨m, hm, hm'⟩ := T.coroot b
      exact ⟨m, (ht b |>.trans hm).symm, hm'.symm⟩
    · intro j
      obtain ⟨m, hm, hm'⟩ := T.simple j
      have e : T.X (C.root (C.L.index j.val)) = T.common.left.eF (F := K) j.val := by
        have hv : C.originPin.pinning.rootVector j = C.raw (C.L.index j.val) :=
          C.vectors.rootVector C.p.base j
        rw [T.X_root, ← hv]
        exact lieMat_rootVector (p := C.originPin) T.generic j
      rw [hs, ← e]
      exact ⟨m, hm.symm, hm'.symm⟩
    · intro _ b _
      obtain ⟨m, hm, hm'⟩ := pair b
      obtain ⟨t, ht'⟩ := T.residue_root_line b
      exact ⟨m, c b, t, by rw [hm, hc], by rw [hm', ht']⟩
  · rw [← hd, T.Z_root]
    exact (map_ne_zero_iff _ (pinnedLieMatrix_injective (p := C.residuePin S)
      T.special)).mpr (S.nonzero a)

variable {l : Type u} [Field l] [Algebra F l]
  {p : SplitPinning (baseChanged F l C.G)} (L : LeviCoordinates p D R)
  (hb : ∀ j, j ∈ p.base.support ↔ C.L.index.symm (L.index j) ∈ C.p.base.support)

/-- The same integral representation as the paired chart origins, indexed by
the root datum of the pinning over the smaller splitting field. -/
def splittingData : ChevalleyData p.rootDatum p.base :=
  (T.common.data.restrictAlong
    (RootPairing.Equiv.comp (toLifted.{u,r} C.originPin) (L.datumEquiv C.originCoords))
    (fun j => (hb j).trans (toLifted_based C.originPin _))).toChevalleyData

theorem splittingData_weight (a : Fin T.n) :
    L.weight.symm ((T.splittingData L hb).wt a) = T.weight a := by
  let e := (toLifted.{u,r} C.originPin).comp (L.datumEquiv C.originCoords)
  apply L.weight.injective
  rw [LinearEquiv.apply_symm_apply]
  apply e.weightEquiv.injective
  change e.weightEquiv (e.weightEquiv.symm (T.common.data.wt a)) =
    (toLifted.{u,r} C.originPin).weightEquiv
      ((L.datumEquiv C.originCoords).weightEquiv (L.weight (T.weight a)))
  rw [LinearEquiv.apply_symm_apply, datumEquiv_weight]
  change _ = (toLifted.{u,r} C.originPin).weightEquiv
    (C.L.weight (C.L.weight.symm (T.common.left.wt a)))
  rw [LinearEquiv.apply_symm_apply]
  exact ((toLifted.{u,r} C.originPin).weightEquiv.apply_symm_apply _).symm

theorem splittingData_map_eF (j : l →ₐ[F] K) (b : p.rootIndex) :
    ((T.splittingData L hb).eF (F := l) b).map j =
      T.common.left.eF (F := K) (C.L.index.symm (L.index b)) := by
  have he : (T.splittingData L hb).e b = T.common.left.e (C.L.index.symm (L.index b)) := rfl
  unfold ChevalleyData.eF
  rw [he]
  ext a d
  simp

variable [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [FiniteDimensional F l] [IsGalois F l]

theorem ord_splittingData_root (M : (T.splittingData L hb).ChevGroup l)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hS : S.NormalizedBy w)
    (j : l →ₐ[F] K) (hv : IsValuationExtension F l)
    (hs : ∀ a : p.base.support, lieAlongEmbedding C.G j (p.pinning.rootVector a) =
      C.root (L.index a.val))
    (ht : ∀ X : ToralPoint D l, ∃ ξ : lieKernel p.torus.toGrp l,
      IsToralTangent ξ (L.coordinates X) ∧ lieAlongEmbedding C.G j (toralVector p ξ) =
        C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, 0))
    (v : R → Additive (lieKernel (baseChanged F l C.G) l))
    (hvec : ∀ a, lieAlongEmbedding C.G j (v a) = C.root a)
    (c : R → lˣ) (hc : ∀ a, pinnedLieMatrix (p := p) M (v a) =
      (c a : l) • (T.splittingData L hb).eF (F := l) (L.index.symm a))
    (a : R) : localFieldOrder l (c a) = 0 := by
  let : Algebra l K := j.toRingHom.toAlgebra
  let : IsScalarTower F l K := IsScalarTower.of_algebraMap_eq fun z => (j.commutes z).symm
  let X : Additive (lieKernel C.G K) →ₗ[K] Matrix (Fin T.n) (Fin T.n) K :=
    pinnedMatrixExtension (p := p) M K
  have he (Y : Additive (lieKernel (baseChanged F l C.G) l)) :
      X (lieAlongEmbedding C.G j Y) = (pinnedLieMatrix (p := p) M Y).map j :=
    pinnedMatrixExtension_map (p := p) M Y
  apply localFieldOrder_eq_zero_of_embedding j hv
  refine T.ord_root_coeff hp hr hC hS X (pinnedMatrixExtension_lie M) ?_ ?_ (fun b => j (c b)) ?_ a
  · intro b
    obtain ⟨ξ, hξ, htor⟩ := ht (toralCoroot l b)
    have heq : j.toRingHom.toAddMonoidHom.toIntLinearMap.comp (toralCoroot l b) =
        toralCoroot K b := by
      apply LinearMap.ext
      intro χ
      change j (toralCoroot l b χ) = _
      rw [toralCoroot_apply, map_intCast, toralCoroot_apply]
    rw [heq] at htor
    rw [T.X_toral, ← htor]
    refine (he (toralVector p ξ)).trans ?_
    rw [pinnedLieMatrix_toral_coords M L _ ξ hξ, Matrix.diagonal_map (map_zero _)]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    simp only [T.splittingData_weight L hb, toralCoroot_apply, map_intCast]
  · intro b
    let u := L.index.symm (C.L.index b.val)
    have hu : L.index u = C.L.index b.val := L.index.apply_symm_apply _
    have hu' : u ∈ p.base.support := by
      rw [hb, hu, Equiv.symm_apply_apply]
      exact b.property
    have hm : pinnedLieMatrix (p := p) M (p.pinning.rootVector ⟨u, hu'⟩) =
        (T.splittingData L hb).eF (F := l) u :=
      lieMat_rootVector (p := p) M ⟨u, hu'⟩
    rw [← hu, ← hs ⟨u, hu'⟩]
    refine (he (p.pinning.rootVector ⟨u, hu'⟩)).trans ?_
    rw [hm, T.splittingData_map_eF L hb, hu, Equiv.symm_apply_apply]
  · intro b
    rw [← hvec]
    refine (he (v b)).trans ?_
    rw [hc]
    have hmap : ∀ (d : l) (m : Matrix (Fin T.n) (Fin T.n) l),
        (d • m).map j = j d • m.map j := by
      intro d m
      apply Matrix.ext
      intro i j'
      exact map_mul j d (m i j')
    rw [hmap, T.splittingData_map_eF L hb, Equiv.apply_symm_apply]

end OriginMatrices

variable {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of l) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

/-- Torus coordinates and descended vectors in the prescribed root lines
determine a Chevalley expansion with all factors of order zero. -/
theorem Chart.exists_chevalleyLieCoordinates (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w)
    (j : l →ₐ[F] K) (hv : IsValuationExtension F l)
    {p : SplitPinning (baseChanged F l C.G)} (L : LeviCoordinates p D R)
    (ht : ∀ X : ToralPoint D l, ∃ ξ : lieKernel p.torus.toGrp l,
      IsToralTangent ξ (L.coordinates X) ∧ lieAlongEmbedding C.G j (toralVector p ξ) =
        C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, 0))
    (hvect : ∀ a : R, ∃ v ∈ weightSpace p.inclusion (L.weight (D.datum.root a)),
      lieAlongEmbedding C.G j v = C.root a) :
    ∃ c : ChevalleyLieCoordinates R (baseChanged F l C.G),
      ∀ (X : ToralPoint D l) (z : R → l),
        lieAlongEmbedding C.G j (c.expand X z) =
          C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, fun a => j (z a)) := by
  classical
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨T⟩ := OriginMatrices.nonempty C S
  choose v hw hvec using hvect
  have hn (a : R) : v a ≠ 0 := by
    intro h
    apply C.root_ne_zero a
    rw [← hvec, h, lieAlongEmbedding, map_zero, map_zero]
  let V : L.RootVectors := ⟨v, hn, hw⟩
  let b := C.p.base.map (C.L.datumEquiv L)
  let q := V.pin b
  let L' := V.coords b
  have hb (i : q.rootIndex) : i ∈ q.base.support ↔ C.L.index.symm (L'.index i) ∈
      C.p.base.support := by
    change i ∈ (C.p.base.map (C.L.datumEquiv L)).support ↔ _
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    change (∃ a ∈ C.p.base.support, L.index.symm (C.L.index a) = i) ↔
      C.L.index.symm (L.index i) ∈ C.p.base.support
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact ha
    · intro hi
      exact ⟨_, hi, by rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
  let E := T.splittingData L' hb
  let : Module.Finite ℤ (characterLattice q.torus) := Module.Finite.equiv L'.weight
  obtain ⟨M⟩ := E.nonempty_chevGroup l
  have H (a : R) : ∃ c : lˣ, pinnedLieMatrix (p := q) M (v a) =
      (c : l) • E.eF (F := l) (L'.index.symm a) := by
    have hmem : v a ∈ weightSpace q.inclusion (q.rootDatum.root (L'.index.symm a)) := by
      rw [← L'.root, Equiv.apply_symm_apply]
      exact hw a
    obtain ⟨c, hc, h⟩ := pinnedLieMatrix_root (p := q) M _ _ hmem (hn a)
    exact ⟨Units.mk0 c hc, h⟩
  choose f hf using H
  have hsimple (a : q.base.support) :
      lieAlongEmbedding C.G j (q.pinning.rootVector a) = C.root (L'.index a.val) := by
    have e : q.pinning.rootVector a = v (L'.index a.val) := V.rootVector b a
    rw [e, hvec]
  have ho := T.ord_splittingData_root L' hb M hp hr hC hS j hv hsimple ht v hvec f hf
  choose ξ hξ he using ht
  let c : ChevalleyLieCoordinates R (baseChanged F l C.G) :=
    ⟨q, L', E, M, f, ho, fun X => toralVector p (ξ X), fun X => ⟨ξ X, hξ X, rfl⟩⟩
  have hroot (a : R) : c.root a = v a := by
    apply pinnedLieMatrix_injective (p := q) M
    unfold ChevalleyLieCoordinates.root
    rw [map_smul, pinnedLieMatrix_derivative, hf]
  refine ⟨c, fun X z => ?_⟩
  have hsum (U : ToralPoint D K) (t : R → K) :
      C.expand (U, t) = C.expand (U, 0) + ∑ a, t a • C.root a := by
    have h : C.expand (0, t) = ∑ a, t a • C.root a := C.roots t
    rw [← h, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsum, ChevalleyLieCoordinates.expand, lieAlongEmbedding, map_add, map_sum, map_add, map_sum]
  refine congrArg₂ (· + ·) (he X) (Finset.sum_congr rfl fun a _ => ?_)
  rw [hroot, map_smul, LinearMap.map_smulₛₗ, ← hvec a]
  rfl

end Langlands.Endoscopy.Weighted.Facet
