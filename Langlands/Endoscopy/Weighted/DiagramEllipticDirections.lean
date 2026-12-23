import Langlands.Endoscopy.Weighted.DiagramFaceRoots
import Langlands.Endoscopy.Weighted.RootFamilyGeometryProof
import Langlands.Endoscopy.Weighted.RootFamilyCentralizersProof

/-! # Real directions and coroots of the elliptic covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalDuality Multiplicative

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

section Direction

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p r : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p} (E : DiagramForwardEllipticFace I r)

/-- Move a direction of the barred torus to the inner form. -/
def DiagramInnerData.direction (J : DiagramInnerData X r) (v : DualDirections h.datum) :
    DualDirections r.datum := v.comp J.lattice.h.symm.toLinearMap.toAddMonoidHom

/-- Ellipticity on integral characters implies vanishing on the Levi
    coroots for every real direction of the fixed dual centre. -/
theorem DiagramForwardEllipticFace.direction_zero (v : DualDirections h.datum)
    (hv : ∀ σ y, v ((pinningStar h.pin σ).val.coweightEquiv y) = v y)
    (hc : ∀ i, v (h.datum.datum.coroot i) = 0) (i : r.datum.I) :
    E.small.direction v (r.datum.datum.coroot i) = 0 := by
  let f := v.toIntLinearMap
  let y := E.small.lattice.h.symm (r.datum.datum.coroot i)
  by_contra hn
  have hn' : f.rangeRestrict y ≠ 0 := fun he => hn (congrArg Subtype.val he)
  let : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  let : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_ne_zero ℤ hn'
  obtain ⟨χ, hχ⟩ := h.datum.datum.toPerfPair.surjective (u.comp f.rangeRestrict)
  have hval (z : h.datum.Y) : h.datum.datum.toLinearMap χ z = u (f.rangeRestrict z) :=
    DFunLike.congr_fun hχ z
  have hfix : χ ∈ fixedDualCocharacters h.datum (pinningStar h.pin) Set.univ := by
    constructor
    · intro σ
      apply h.datum.datum.toPerfPair.injective
      apply LinearMap.ext
      intro z
      change h.datum.datum.toLinearMap ((pinningStar h.pin σ).val.weightEquiv χ) z =
        h.datum.datum.toLinearMap χ z
      rw [RootPairing.Equiv.toLinearMap_weightEquiv, hval, hval]
      exact congrArg u (Subtype.ext (hv σ z))
    · intro j _
      change h.datum.datum.toLinearMap χ (h.datum.datum.coroot j) = 0
      rw [hval, show f.rangeRestrict (h.datum.datum.coroot j) = 0 from Subtype.ext (hc j), map_zero]
  have hm : E.small.pull.symm χ ∈ fixedDualCocharacters r.datum (pinningStar r.pin) Set.univ := by
    rw [← E.elliptic, Set.mem_preimage, LinearEquiv.apply_symm_apply]
    exact hfix
  apply hu
  rw [← hval, ← E.small.pull.apply_symm_apply χ, E.small.pairing]
  change r.datum.datum.toLinearMap _ (E.small.lattice.h y) = 0
  rw [show E.small.lattice.h y = r.datum.datum.coroot i from LinearEquiv.apply_symm_apply _ _]
  exact hm.2 i trivial

end Direction

namespace EllipticRootFamily

universe u
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : EllipticRootBase D K B Γ V} (Y : EllipticRootFamily S) (L : S.Bar) (q : S.Lift)

/-- Every direction of the selected Levi space gives a direction in the
    fixed centre of the induced barred group at the projected lift. -/
theorem direction_mem_induced {x : V} (hx : x ∈ L.space) :
    S.a x ∈ torusDirections B ((Y.bar L).P.Gs ((Y.proj L).project q)).fixed := by
  have geom := (rootFamilyGeometry D K B Γ V S Y).1
  have hle := (((ellipticLiftCenters B Γ).2 (Y.bar L).Y (Y.bar L).P (geom.ad L)).2
    (Y.bar L).ordinary).2 ((Y.proj L).project q) |>.1
  rw [← (Y.bar L).P.fixGs]
  apply torusDirections_mono ((Y.bar L).Y.fixedG_le.trans hle)
  rw [← geom.restrictL, ← geom.bar]
  exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

end EllipticRootFamily
end Langlands.Endoscopy.Weighted
