import Langlands.Endoscopy.Tempered.DeterminantCovarianceStatement
import Langlands.Endoscopy.Tempered.WeylTwistProof
import Langlands.Endoscopy.Tempered.ExtensionDeterminant
import Langlands.Endoscopy.Tempered.ReflectionSign
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Determinant twist of the paired operators -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification PacketTable Packet ClassicalTits InducedLabels
open scoped Classical

universe u v w i g r o a f l

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

private theorem inverse_sign (hz : (B.P x).family.det (z _) = 0)
    (χ : (B.group x).X →* ℂˣ)
    (hχ : ∀ t, (χ t : ℂ) = if t ∈ (B.group x).identity then 1 else -1)
    (hc : ReflectionChart.{u,v,w,i,g,r,o,a,f,l} R q)
    (j : Fin q.t) (hj : B.C.goodType (B.P x).group (q.gl j)) :
    (χ (R.lift q (q.reflGen j).2).rep⁻¹ : ℂ) =
      detCharacter B x hz (q.componentHom (q.reflGen j)).toAdd := by
  obtain ⟨F, _, _, L, _, _, _, m, d, b, hb, X, hX, h⟩ := hc
  obtain ⟨s, hs, y, hy, hread⟩ := h j hj
  trans (χ (R.lift q (q.reflGen j).2).rep : ℂ)
  · simp only [hχ, inv_mem_iff]
  exact (reflectionSign B x q hz j hj).2 R χ hχ hb X hX s hs y hy hread

private theorem smooth_project (d : q.Class) :
    IsSmooth ((R.linear.inducing q d).comp (R.model q).project) :=
  Langlands.isSmooth_comp _ (R.model q).contProject
    (MixedProductTensor.isSmooth_external (FiniteTensor.isSmooth_external
      (fun j => ((R.linear.group (B.C.dim (q.gl j))).model (R.linear.rep (q.gl j))).representation)
      (fun j => ((R.linear.group (B.C.dim (q.gl j))).model (R.linear.rep (q.gl j))).property))
      ((B.group q.residual).model d.val).property)

end InducedLabels

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
theorem determinantCovariance : DeterminantCovarianceStatement.{u,v,w,i,g,r,o,a,f,l} := by
  intro W _ _ K B D R x q F Y hz χ y hq hx ht hy hk hf lower hl hθ hzero hres hχ hp hm hu hc hi
  obtain ⟨hinc, H⟩ := extensionDeterminant R q F Y hz χ hq hx ht hy hk hf lower hl hθ hzero hres hp
  have hopen : IsOpen (χ.ker : Set (B.group x).X) := by
    apply χ.ker.isOpen_of_openSubgroup (U := (B.group x).identity)
    intro t ht
    exact Units.ext ((hχ t).trans (ite_eq_left ht))
  intro c
  obtain ⟨d, e, he, hExt⟩ := H c
  obtain ⟨E, hE, hN⟩ := weylTwist (R.model q).P (R.model q).half
    ((R.linear.inducing q c).comp (R.model q).project)
    ((R.linear.inducing q d).comp (R.model q).project)
    χ e (R.model q).closed (smooth_project R q d) hopen he
  refine ⟨d, E, ?_, ?_⟩
  · intro k f
    let a := (B.P q.residual).family.centralRelations.mkQ (Packet.e k)
    let n := q.residualGen (.ofAdd a)
    have hsgn : detCharacter B x hz (q.componentHom n).toAdd =
        parityCharacter ((B.P y).family.det (Packet.e k)) := by
      unfold n
      rw [q.componentHom_residual]
      exact congrArg parityCharacter (hinc (Packet.e k))
    have hcomm := hExt 1 (Packet.e k) (fun h => (hm h).1 k)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (R.extension q 1 a d).toLinearEquiv ((R.normalized q 1 d (E f)).val.val g) =
      detCharacter B x hz (q.componentHom n).toAdd • (E (R.pairedOp q c n f)).val.val g
    rw [hsgn, hE, hu d]
    change (R.extension q 1 a d).toLinearEquiv ((E f).val.val g) =
      _ • (χ g : ℂ) • e ((R.extension q 1 a c).toLinearEquiv ((R.normalized q 1 c f).val.val g))
    rw [hu c, hE, map_smul, smul_comm (parityCharacter _)]
    exact congrArg ((χ g : ℂ) • ·) (hcomm (f.val.val g))
  · intro j hj f
    let w := (q.reflGen j).2
    have hcomm := hExt w 0 (fun h => (hm h).2 j hj)
    simp only [map_zero, parityCharacter.map_zero_eq_one, one_smul] at hcomm
    obtain ⟨A, hker, hr⟩ := hi j hj
    apply Subtype.ext
    apply Subtype.ext
    funext g
    have hv : (R.normalized q w d (E f)).val.val g =
        (χ (R.lift q w).rep⁻¹ : ℂ) • (χ g : ℂ) • e ((R.normalized q w c f).val.val g) :=
      hN _ A _ _ hker (hr c) (hr d) f g
    change (R.extension q w 0 d).toLinearEquiv ((R.normalized q w d (E f)).val.val g) =
      detCharacter B x hz (q.componentHom (q.reflGen j)).toAdd •
        (E (R.pairedOp q c (q.reflGen j) f)).val.val g
    rw [hE, hv, inverse_sign R q hz χ hχ hc j hj, map_smul, map_smul, hcomm]
    rfl

end Langlands.Endoscopy.Tempered
