import Langlands.Endoscopy.Weighted.FacetLeadingData
import Langlands.Endoscopy.Weighted.FacetOrbitDepthModel
import Langlands.Endoscopy.Weighted.FacetSplitChart
import Langlands.Endoscopy.Weighted.FacetOriginPinning
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # The two matrix models for leading terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Leading

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite affineBaseChange splitAffineBaseChange chevGroupAffine

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {w : Words W}

section Model

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

/-- Compute the image of one prescribed word vector, retaining the integral matrix. -/
theorem lieMat_raw [Infinite K] [p.rootDatum.IsReduced]
    (T : SimpleRootData p.rootDatum p.base) (H : T.toChevalleyLieData.toChevalleyData.ChevGroup K)
    (b : w.base ≃ p.base.support) (m : KostantRootMaps p (fun _ => 1))
    (a : W) {v : Additive (lieKernel G K)}
    (hv : v = adjoint G K ((w.word a).map (fun j => m.simpleLift (b j))).prod
      (p.pinning.rootVector (b (w.start a)))) :
    H.lieMat K (Lie.targetMapLinear (p.chevalleyIso H).groupIso.inv K v) =
      (wordMatrix T b a).map (Int.castRingHom K) := by
  rw [hv]
  have h := PinnedWordSign.lieMat_word_rootVector T H m (exists_ne_zero_one_add_ne_zero K)
    ((w.word a).map b) (b (w.start a))
  rw [List.map_map] at h
  exact h

end Model

variable {k : Type r} [Field k]

section Local

variable [Finite k]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- In the local chart take the Chevalley realization, recording its weights
and the precise integral lifts of its root matrices. -/
theorem local_model (M : Chart W P)
    (T : SimpleRootData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base)
    (b : w.base ≃ M.p.base.support) (m : KostantRootMaps M.p.toSplitPinning (fun _ => 1))
    (hb : ∀ j, M.L.index (b j).val = j.val)
    (hv : ∀ a : W, M.raw a =
      adjoint (extG M.G) K ((w.word a).map (fun j => m.simpleLift (b j))).prod
        (M.p.pinning.rootVector (b (w.start a)))) :
    ∃ ρ : M.MatrixRealization (Fin T.n),
      (∀ c, ρ.weight c = M.L.weight.symm (T.wt c)) ∧
      ∀ a, ρ.rootMatrix a = (wordMatrix T b a).map (Int.castRingHom K) := by
  let : Module.Finite ℤ (characterLattice M.p.toSplitPinning.torus) := Module.Finite.equiv M.L.weight
  have : M.p.toSplitPinning.rootDatum.IsReduced := M.p.toSplitPinning.isReduced
  obtain ⟨H⟩ := T.toChevalleyLieData.toChevalleyData.nonempty_chevGroup K
  have hw : M.FromWords w := ⟨b, m, hb, hv⟩
  refine ⟨M.matrixRealizationOfChevalley H (hw.ord_lieMat_raw H), fun _ => rfl, fun a => ?_⟩
  exact lieMat_raw T H b m a (hv a)

end Local

section Residue

local notation "κ" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k κ)) G

/-- Over the algebraic closure of the residue field, the differential of
an algebraic representation gives the same integral formula. -/
theorem split_model (S : SplitChart W k)
    (T : SimpleRootData S.p.toSplitPinning.rootDatum S.p.toSplitPinning.base)
    (b : w.base ≃ S.p.base.support) (m : KostantRootMaps S.p.toSplitPinning (fun _ => 1))
    (hv : ∀ a : W, S.raw a =
      adjoint (extG S.G) κ ((w.word a).map (fun j => m.simpleLift (b j))).prod
        (S.p.pinning.rootVector (b (w.start a)))) :
    ∃ τ : MatrixRepresentation (extG S.G) (Fin T.n),
      Function.Injective (τ.kernelDifferential κ) ∧
      ∀ (Y : ToralPoint D κ) (z : W → κ),
        τ.kernelDifferential κ ((Lie.kernelBaseChangeLinearEquiv k κ S.G κ).symm
          (S.expand (Y, z))) = Matrix.diagonal (fun c => Y (S.L.weight.symm (T.wt c))) +
            ∑ a, z a • (wordMatrix T b a).map (Int.castRingHom κ) := by
  let : Module.Finite ℤ (characterLattice S.p.toSplitPinning.torus) := Module.Finite.equiv S.L.weight
  have : S.p.toSplitPinning.rootDatum.IsReduced := S.p.toSplitPinning.isReduced
  obtain ⟨H⟩ := T.toChevalleyLieData.toChevalleyData.nonempty_chevGroup κ
  let i : MatrixRepresentation H.H (Fin T.n) := H.i
  let ψ := (S.p.toSplitPinning.chevalleyIso H).groupIso
  let τ := i.restrict ψ.inv
  have hτ (x : Additive (lieKernel (extG S.G) κ)) :
      τ.kernelDifferential κ x = H.lieMat κ (Lie.targetMapLinear ψ.inv κ x) :=
    i.tangentMatrix_restrict ψ.inv x.toMul
  refine ⟨τ, ?_, fun Y z => ?_⟩
  · intro x y h
    rw [hτ, hτ] at h
    exact PinnedWordSign.lieMat_targetMapLinear_injective T H h
  obtain ⟨ξ, hξ, hY⟩ := S.toral Y
  have hsum : (Y, z) = (Y, (0 : W → κ)) + (0, z) := by simp
  rw [hsum, map_add, hY, S.roots, map_add, LinearEquiv.symm_apply_apply, map_add]
  congr 1
  · rw [hτ]
    exact pinnedLieMatrix_toral_coords H S.L Y ξ hξ
  · simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [hτ]
    exact congrArg (fun X => z a • X) (lieMat_raw T H b m a (hv a))

end Residue
end Langlands.Endoscopy.Weighted.Facet.Leading
