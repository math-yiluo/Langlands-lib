import Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer
import Langlands.GroupScheme.CocharacterTransport

/-! # Galois twists of isomorphisms of tori over the algebraic closure

For `σ ∈ Aut(F̄/F)` and an isomorphism `f` between base changes to `F̄` of two tori over `F`,
`twistIso σ f` is the base change of `f` along `Spec σ`, read through the canonical descent
identifications of both base changes. The twist intertwines the Galois actions on cocharacters
(`galoisRepresentation_comp_twistIso`), and the twist of an admissible isomorphism is again
admissible (`admissibleVia_twistIso`).
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

namespace AdmissibleGaloisTwist

open _root_.Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist (twistIso dualPullback_twistIso)

section Admissible

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The Galois twist of an admissible isomorphism is admissible: the conjugating element is
changed by lifts of the Galois element to the two L-groups. -/
theorem admissibleVia_twistIso (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ x', AdmissibleVia M A b a (twistIso σ f) x' := by
  obtain ⟨ga, hga, hja⟩ := (M.isDual a).2.2.2.2.2 σ
  obtain ⟨gb, hgb, hjb⟩ := A.exists_lift_embed b σ
  have hgb' : ((gb : ComplexGL L.n), σ) ∈ L.group := A.D.le hgb
  have hx : (x, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group := h.1
  refine ⟨ga * x * gb⁻¹, ?_, fun z => ?_⟩
  · have hm := L.group.mul_mem (L.group.mul_mem hga hx) (L.group.inv_mem hgb')
    change (ga * x * gb⁻¹, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group
    convert hm using 1
    ext
    · rfl
    · simp
  · let w : TorusDualPoints a := z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative
    have h2 : x * A.model.embed b (dualPullback b a f.hom w) * x⁻¹ = M.embed a w := h.2 w
    have h3 := hja w
    have h4 : w.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
      refine MonoidHom.ext fun v => ?_
      change z (Multiplicative.ofAdd (torusAction a σ (torusAction a σ⁻¹
        (Multiplicative.toAdd v)))) = z v
      rw [Representation.self_inv_apply]
      rfl
    rw [h4] at h3
    show (ga * x * gb⁻¹) * A.model.embed b (dualPullback b a (twistIso σ f).hom z) *
      (ga * x * gb⁻¹)⁻¹ = M.embed a z
    rw [dualPullback_twistIso, ← hjb]
    calc (ga * x * gb⁻¹) * (gb * A.model.embed b (dualPullback b a f.hom w) * gb⁻¹) *
          (ga * x * gb⁻¹)⁻¹ = ga * (x * A.model.embed b (dualPullback b a f.hom w) * x⁻¹) *
            ga⁻¹ := by group
      _ = M.embed a z := by rw [h2, h3]

end Admissible

end AdmissibleGaloisTwist

end Langlands.Stabilization.Elliptic.GaloisTransfer
