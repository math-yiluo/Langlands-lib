import Langlands.BaseChange.Unitary.SimilitudeRigidPoint
import Langlands.BaseChange.Unitary.SimilitudeDualNumberTensor
import Langlands.BaseChange.Unitary.SimilitudeCentralizerDescent
import Langlands.GroupScheme.AffineWeilUnitGalois

/-! # Infinitesimal rigidity of a stable ordered norm -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution (dualNumberTensor)
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [FiniteDimensional k L]
  [Algebra k F] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
local notation "C" => CommRingCat.of k
local notation "J" => AffineWeil.unit k L G

section Unit

variable {T U : Type} [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]

private theorem groundPoints_naturality (f : T →ₐ[k] U)
    (p : (H).affinePoints (CommAlgCat.of C T)) :
    AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C U)
        ((H).affinePointMap (CommAlgCat.ofHom f) p) =
      (G).affinePointMap
        (CommAlgCat.ofHom ((Algebra.TensorProduct.lTensor (S := L) L f).restrictScalars k))
        (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T) p) := by
  let t := Algebra.TensorProduct.lTensor (S := L) L f
  let q := AffineWeil.pointsEquiv k L (AffineWeil.unitBaseChange k L G) T p
  apply (affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G).injective
  change affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G
      ((affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G).symm _) =
    affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G
      ((G).affinePointMap (CommAlgCat.ofHom (t.restrictScalars k))
        ((affinePointsBaseChangeMulEquiv k L (L ⊗[k] T) G).symm q))
  rw [MulEquiv.apply_symm_apply, ← affinePointsBaseChangeMulEquiv_naturality,
    MulEquiv.apply_symm_apply]
  exact AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) f p

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem affineMap_inj (t : T ≃ₐ[k] U) : Function.Injective (Lie.affineMap G t.toAlgHom) := by
  intro x y he
  have h := congrArg (Lie.affineMap G t.symm.toAlgHom) he
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, AlgEquiv.symm_comp,
    Lie.affineMap_id, Lie.affineMap_id] at h
  exact h

private theorem rigid_unit (x : G.affinePoints (CommAlgCat.of k F))
    (hx : SimilitudeRigidPoint (Lie.affineMap G
      (Algebra.TensorProduct.includeLeft : F →ₐ[k] F ⊗[k] L) x)) :
    SimilitudeRigidPoint (G.affinePointsTarget J (CommAlgCat.of k F) x) := by
  let e := AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k (DualNumber F))
  let t : L ⊗[k] DualNumber F ≃ₐ[k] DualNumber (F ⊗[k] L) :=
    (Algebra.TensorProduct.comm k L (DualNumber F)).trans dualNumberTensor
  let j := (Lie.affineMap G t.toAlgHom).comp e.toMonoidHom
  have hj : Function.Injective j := by
    intro a b h
    apply e.injective
    apply affineMap_inj (G := G) (T := L ⊗[k] DualNumber F) (U := DualNumber (F ⊗[k] L)) t
    exact h
  apply SimilitudeRigidAction.inner_of_injective (r' := Lie.reduction G (A := F ⊗[k] L)) j hj
  · intro a ha
    let p := TrivSqZeroExt.fstHom k F F
    let q := TrivSqZeroExt.fstHom k (F ⊗[k] L) (F ⊗[k] L)
    let u := (Algebra.TensorProduct.lTensor (S := L) L p).restrictScalars k
    let c := Algebra.TensorProduct.comm k L F
    have he : Lie.affineMap G u (e a) = 1 :=
      (groundPoints_naturality p a).symm.trans (by
        change AffineWeil.unitGroundPointsEquiv k L G _ (Lie.reduction H a) = 1
        rw [ha, map_one])
    have ht : q.comp t.toAlgHom = c.toAlgHom.comp u := by
      apply AlgHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    change Lie.affineMap G q (Lie.affineMap G t.toAlgHom (e a)) = 1
    rw [← Lie.affineMap_comp, ht, Lie.affineMap_comp, he, map_one]
  · let i : F →ₐ[k] F ⊗[k] L := Algebra.TensorProduct.includeLeft
    let a := TrivSqZeroExt.inlAlgHom k F F
    let b := TrivSqZeroExt.inlAlgHom k (F ⊗[k] L) (F ⊗[k] L)
    let u : DualNumber F →ₐ[k] L ⊗[k] DualNumber F := Algebra.TensorProduct.includeRight
    have he : e (Lie.constant H (G.affinePointsTarget J _ x)) =
        Lie.affineMap G u (Lie.affineMap G a x) := by
      have hn := DFunLike.congr_fun (G.affinePointsTarget_naturality J (CommAlgCat.ofHom a)) x
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hn
      exact (congrArg e hn).trans (AffineWeil.unitGroundPointsEquiv_unit k L G _ _)
    have ht : (t.toAlgHom.comp u).comp a = b.comp i := by
      apply AlgHom.ext
      intro z
      exact TrivSqZeroExt.ext rfl (show (0 : F) ⊗ₜ[k] (1 : L) = 0 by simp)
    have hm : j (Lie.constant H (G.affinePointsTarget J _ x)) =
        Lie.constant G (Lie.affineMap G i x) := by
      change Lie.affineMap G t.toAlgHom (e _) = Lie.affineMap G b (Lie.affineMap G i x)
      rw [he, ← Lie.affineMap_comp, ← Lie.affineMap_comp, ht, Lie.affineMap_comp]
    rw [hm]
    exact hx

end Unit

local notation "Ω" => AlgebraicClosure F
local notation "Pv" => CommAlgCat.of k F
local notation "lift" => geometricPointMap (k := k) (F := F)

variable {g : G.affinePoints (CommAlgCat.of k F)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}

theorem similitudeRigidPoint_of_stable
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G g) t)
    {x : G.affinePoints Pv} (hx : SimilitudeStablyConjugate (F := F) (G := G) g x) : SimilitudeRigidPoint x := by
  obtain ⟨c, _, hc⟩ := IsTwistedConjugate.symm hx
  apply SimilitudeRigidPoint.of_geometric
  exact SimilitudeRigidPoint.of_conj (similitudeRigidPoint_of_torus (S := Ω) ht) c hc

theorem similitudeRigidPoint_of_norm
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G g) t)
    {τ : Aut H} {d : ℕ} {u : (H).affinePoints Pv} (hu : IsSimilitudeStableNorm (F := F) J τ d g u) :
    SimilitudeRigidPoint (similitudeOrderedNorm ((H).affinePointsTarget τ.asIso.hom Pv) d u) := by
  obtain ⟨c, _, hc⟩ := hu
  apply SimilitudeRigidPoint.of_geometric
  refine SimilitudeRigidPoint.of_conj ?_ c hc
  rw [geometricPointMap_target]
  apply rigid_unit
  change SimilitudeRigidPoint (Lie.affineMap G _
    (Lie.affineMap G ((Algebra.ofId F Ω).restrictScalars k) g))
  rw [← Lie.affineMap_comp]
  exact similitudeRigidPoint_of_torus (S := Ω ⊗[k] L) ht

end Langlands.BaseChange.Unitary
