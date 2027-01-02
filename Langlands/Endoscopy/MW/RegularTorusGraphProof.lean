import Langlands.Endoscopy.MW.RegularTorusGraph
import Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap

/-! # Independence of the full torus graph -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer SpaceNorm
open private target_conjugator kernel_conjugator conj_fixing_origin
  from Langlands.Endoscopy.SimultaneousTransfer.NormClass
open private NormChart.sourceT_of_conj
  from Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
open private NormChart.conjugate_range NormChart.pull_regular
  from Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

namespace SpaceNorm
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
  (N : NormChart α β)

private theorem move_source (x x' z a : rationalPoints G)
    (u b s c : rationalPoints N.P.torus.toGrp)
    (hb : N.sourceT b = z * N.sourceT u * x' * x⁻¹)
    (hs : x * a * x⁻¹ = N.sourceT s) (hc : z⁻¹ * N.sourceT s * z = N.sourceT c) :
    x' * a * x'⁻¹ = N.sourceT c := by
  have hx : x' = (N.sourceT u)⁻¹ * (z⁻¹ * N.sourceT b * x) := by rw [hb]; group
  calc
    _ = (N.sourceT u)⁻¹ * (z⁻¹ * (N.sourceT b * (x * a * x⁻¹) * (N.sourceT b)⁻¹) * z) *
        N.sourceT u := by rw [hx]; group
    _ = _ := by
      rw [hs, ((Commute.all b s).map N.sourceT).eq, mul_inv_cancel_right, hc,
        mul_assoc, ← ((Commute.all u c).map N.sourceT).eq, inv_mul_cancel_left]

private theorem move_target {X : Type*} [Group X] (y y' a b c : X)
    (hb : y * a * y⁻¹ = b) (hc : y' * y⁻¹ * b * (y' * y⁻¹)⁻¹ = c) :
    y' * a * y'⁻¹ = c := by
  rw [← hc, ← hb]
  group

end SpaceNorm

theorem regularTorusGraph : RegularTorusGraphStatement.{u} := by
  intro k _ _ _ G H _ _ α β N hw δ p hp r x' y' hx' hy' a b
  obtain ⟨m⟩ := hp
  refine ⟨?_, fun h => ⟨r, x', y', hx', hy', h⟩⟩
  rintro ⟨t, x, y, hx, hy, s, ha, hb⟩
  obtain ⟨mt⟩ := NormChart.pull_regular N t p x m hx
  obtain ⟨mr⟩ := NormChart.pull_regular N r p x' m hx'
  let d := y' * y⁻¹
  have hd : d * N.targetT (N.ξPoints t) * d⁻¹ = N.targetT (N.ξPoints r) :=
    target_conjugator N y y' _ _ (hy.trans hy'.symm)
  have hd' : d⁻¹ * N.targetT (N.ξPoints r) * (d⁻¹)⁻¹ = N.targetT (N.ξPoints t) := by
    rw [← hd]; group
  obtain ⟨z, hz, lift⟩ := hw d⁻¹ (fun v => by
    rw [inv_inv]; exact NormChart.conjugate_range N hw t r mr d hd v)
    (NormChart.conjugate_range N hw r t mt d⁻¹ hd')
  obtain ⟨l, hl, el⟩ := lift t
  rw [inv_inv] at el
  have : Mono N.Q.inclusion.hom.hom := N.Q.isMaximalTorus.2.1.mono_overHom
  have he : N.ξPoints l = N.ξPoints r := (cancel_mono N.Q.inclusion.hom.hom).mp (el.symm.trans hd)
  obtain ⟨u, hu⟩ := kernel_conjugator N l r he
  obtain ⟨v, hv⟩ := NormChart.sourceT_of_conj N t mt (z * N.sourceT u * x' * x⁻¹) (by
    rw [TwistedSpace.conj_mul, TwistedSpace.conj_mul, TwistedSpace.conj_mul,
      conj_fixing_origin α hz, hl, hu, hx', ← hx, ← TwistedSpace.conj_mul,
      mul_inv_cancel, ParabolicChart.conj_one])
  obtain ⟨c, hc, ec⟩ := lift s
  rw [inv_inv] at ec
  exact ⟨c, move_source N x x' z a u v s c hv ha hc, move_target y y' b _ _ hb ec⟩

end Langlands.Endoscopy.MW
