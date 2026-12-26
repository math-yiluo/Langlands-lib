import Langlands.Endoscopy.CoTempered.MixedHatted
import Langlands.Endoscopy.CoTempered.MixedHattedShapes
import Langlands.Endoscopy.CoTempered.MixedHattedFamily

/-! # The same-type hatted auxiliary family of case (c) -/

namespace Langlands.Endoscopy.CoTempered

universe u g r i o w t v k

/-- The same-type hatted family of AGIKMS Lemma 7.6.2 in case (c), with the presentations
of the mixed block and of the smaller A-parameter. -/
theorem mixedHatted : MixedHattedStatement.{u,g,r,i,o,w,t,v,k} := by
  intro W _ X C hC V _ _ K B x p T R ε hb hgl m ρ hρ hc n A hA
  have hd := C.hd
  have hd1 : (((C.d - 1).toPNat' : ℕ+) : ℕ) = C.d - 1 := by
    rw [Nat.toPNat'_coe]
    simp only [show 0 < C.d - 1 by omega, ↓reduceIte]
  have hswap := MixedHattedShapes.swap_shape ρ C.ρ (C.d - 1).toPNat' A hA
  rw [hd1] at hswap
  exact ⟨MixedHattedShapes.diagonal_shape ρ C.ρ C.d hd A hA, hswap,
    fun ψ b a c e g hψ hm =>
      MixedHattedShapes.arthur_shape ρ (MixedGamma.base C) C.ρ (C.d - 1) ψ b a c e g hψ hm,
    fun dual hρd hg =>
      MixedHattedFamily.exists_family X C hC R ε hb hgl ρ hρ hc A hA dual hρd hg⟩

end Langlands.Endoscopy.CoTempered
