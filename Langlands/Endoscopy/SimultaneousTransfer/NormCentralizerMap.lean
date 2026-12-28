import Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
import Langlands.Endoscopy.Transfer.CentralizerNorm

/-! # Independence of the centralizer correspondence from a norm diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LeviCentralizerProof
open private target_conjugator kernel_conjugator conj_fixing_origin
  from Langlands.Endoscopy.SimultaneousTransfer.NormClass
open private NormChart.sourceT_of_conj from Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}

namespace NormChart
variable (N : NormChart α θ)

/-- The stabilizer norm graph in dot notation for a norm chart. -/
abbrev CentralizerPair (δ : rationalPoints H) (p u : rationalPoints G) (v : rationalPoints H) : Prop :=
  Transfer.CentralizerNorm.Graph N δ p u v

variable [CharZero K] [IsAlgClosed K]

private theorem conjugate_range (weyl : N.WeylCompatibility)
    (t r : rationalPoints N.P.torus.toGrp) (m : RegularModel α (N.sourceT r * N.e))
    (d : rationalPoints H) (hd : d * N.targetT (N.ξPoints t) * d⁻¹ = N.targetT (N.ξPoints r))
    (z : rationalPoints N.Q.torus.toGrp) : d * N.targetT z * d⁻¹ ∈ N.targetT.range := by
  apply SubgroupFunctor.mem_range.mp
  have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
  rw [N.targetCentralizer r weyl m, mem_pointCentralizer, hu, Category.id_comp, ← hd]
  exact ((Commute.all z (N.ξPoints t)).map N.targetT).map (MulAut.conj d)

omit [CharZero K] [IsAlgClosed K] in
private theorem source_coordinate (t : rationalPoints N.P.torus.toGrp)
    (m : RegularModel α (N.sourceT t * N.e)) (x x' z u : rationalPoints G)
    (a s s' : rationalPoints N.P.torus.toGrp)
    (hx : x * u * x⁻¹ = N.sourceT s) (hx' : x' * u * x'⁻¹ = N.sourceT s')
    (hz : (rationalTwist α).conj (z * N.sourceT a * x') (N.sourceT t * N.e) =
      (rationalTwist α).conj x (N.sourceT t * N.e)) :
    z⁻¹ * N.sourceT s * z = x' * u * x'⁻¹ := by
  have h := NormChart.sourceT_of_conj N t m (z * N.sourceT a * x' * x⁻¹) (by
    rw [TwistedSpace.conj_mul, hz, ← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one])
  obtain ⟨b, hb⟩ := h
  have he : N.sourceT a * x' = z⁻¹ * N.sourceT b * x := by rw [hb]; group
  have hv : N.sourceT a * (x' * u * x'⁻¹) * (N.sourceT a)⁻¹ = z⁻¹ * N.sourceT s * z := by
    calc
      _ = (N.sourceT a * x') * u * (N.sourceT a * x')⁻¹ := by group
      _ = z⁻¹ * (N.sourceT b * (x * u * x⁻¹) * (N.sourceT b)⁻¹) * z := by rw [he]; group
      _ = _ := by rw [hx, ((Commute.all b s).map N.sourceT).eq, mul_inv_cancel_right]
  rw [hx', ((Commute.all a s').map N.sourceT).eq, mul_inv_cancel_right] at hv
  exact hv.symm.trans hx'.symm

omit [CharZero K] [IsAlgClosed K] in
private theorem pull_regular (t : rationalPoints N.P.torus.toGrp) (p x : rationalPoints G)
    (m : RegularModel α p) (hp : (rationalTwist α).conj x (N.sourceT t * N.e) = p) :
    Nonempty (RegularModel α (N.sourceT t * N.e)) := by
  subst p
  have he := m.transport (G.innerIso x⁻¹) (adjointAt_conj _ _ _)
  rw [← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one] at he
  exact ⟨he⟩

variable {N}

/-- Weyl compatibility and strong regularity make the target torus
coordinate independent of the chosen simultaneous conjugators. -/
theorem CentralizerPair.unique (weyl : N.WeylCompatibility) {p u : rationalPoints G}
    (m : RegularModel α p) {δ v v' : rationalPoints H} (h : N.CentralizerPair δ p u v)
    (h' : N.CentralizerPair δ p u v') : v = v' := by
  obtain ⟨t, x, y, hx, hy, s, hu, hv⟩ := h
  obtain ⟨r, x', y', hx', hy', s', hu', hv'⟩ := h'
  obtain ⟨mt⟩ := N.pull_regular t p x m hx
  obtain ⟨mr⟩ := N.pull_regular r p x' m hx'
  let d := y' * y⁻¹
  have hd : d * N.targetT (N.ξPoints t) * d⁻¹ = N.targetT (N.ξPoints r) :=
    target_conjugator N y y' _ _ (hy.trans hy'.symm)
  have hd' : d⁻¹ * N.targetT (N.ξPoints r) * (d⁻¹)⁻¹ = N.targetT (N.ξPoints t) := by
    rw [← hd]; group
  obtain ⟨z, hz, lift⟩ := weyl d⁻¹ (fun a => by
    rw [inv_inv]; exact N.conjugate_range weyl t r mr d hd a)
    (N.conjugate_range weyl r t mt d⁻¹ hd')
  obtain ⟨l, hl, el⟩ := lift t
  rw [inv_inv] at el
  have : Mono N.Q.inclusion.hom.hom := N.Q.isMaximalTorus.2.1.mono_overHom
  have : Mono N.P.inclusion.hom.hom := N.P.isMaximalTorus.2.1.mono_overHom
  have eq : N.ξPoints l = N.ξPoints r :=
    (cancel_mono N.Q.inclusion.hom.hom).mp (el.symm.trans hd)
  obtain ⟨a, ha⟩ := kernel_conjugator N l r eq
  have hmap := N.source_coordinate t mt x x' z u a s s' hu hu' (by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, conj_fixing_origin α hz, hl, ha, hx', hx])
  obtain ⟨c, hc, ec⟩ := lift s
  have hcs : c = s' := (cancel_mono N.P.inclusion.hom.hom).mp (hc.symm.trans (hmap.trans hu'))
  rw [hcs, inv_inv, ← hv, ← hv'] at ec
  have e : y' * v * y'⁻¹ = y' * v' * y'⁻¹ := by
    rw [← ec]
    unfold d
    group
  exact mul_left_cancel (mul_right_cancel e)

end NormChart
end Langlands.Endoscopy.SimultaneousTransfer
