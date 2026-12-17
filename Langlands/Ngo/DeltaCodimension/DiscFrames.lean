import Langlands.Ngo.Hitchin.LineTwistOpen
import Langlands.Ngo.EtaleTwist
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.GroupScheme.SchemeActionRationalOrbit

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.CommutativeAlgebra.HenselianSections

universe u w

namespace Langlands.Ngo.DeltaCodimension.DiscCover

open Hitchin

variable {X : Scheme.{u}} {K : Type u} [Field K] (d : Spec (.of (PowerSeries K)) ⟶ X)

theorem lineFrame (D : LineBundle X) : Nonempty (LineFrame D (Over.mk d)) := by
  obtain ⟨V, i, _, ⟨e⟩, h⟩ := exists_framed_neighborhood D (Over.mk d)
    (IsLocalRing.closedPoint (PowerSeries K))
  have hr : Set.range (𝟙 (Spec (.of (PowerSeries K))) : _ ⟶ _) ⊆ Set.range i.left := by
    intro x _
    exact (IsLocalRing.specializes_closedPoint x).mem_open i.left.isOpenMap.isOpen_range h
  let p := IsOpenImmersion.lift i.left (𝟙 _) hr
  have hp : p ≫ i.left = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  let g : Over.mk d ⟶ V := Over.homMk p (by rw [← Over.w i, ← Category.assoc, hp, Category.id_comp])
  exact ⟨e.restrict g⟩

set_option backward.isDefEq.respectTransparency false in
theorem torsorFrame [IsAlgClosed K] {Θ : Type w} [Group Θ] (ρ : EtaleRightTorsor X Θ) :
    Nonempty (ρ.F.obj (op (Over.mk d))) := by
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  have hK : Function.Surjective (algebraMap (PowerSeries K) K) :=
    fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  let r := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) K))
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback d).locally_nonempty
  obtain ⟨i, z, hz⟩ := 𝒰.exists_eq (r (IsLocalRing.closedPoint K))
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨b, hb⟩ := exists_rationalPoint_lift_of_mem_range (𝒰.f i) r ⟨z, hz⟩
  obtain ⟨s, hs, -⟩ := exists_section_of_smooth_of_surjective hK (𝒰.f i) b hb
  let g : Over.mk d ⟶ Over.mk (𝒰.f i ≫ d) :=
    Over.homMk s (show s ≫ 𝒰.f i ≫ d = d by rw [← Category.assoc, hs, Category.id_comp])
  exact (h𝒰 i).map (ρ.F.map g.op)

end Langlands.Ngo.DeltaCodimension.DiscCover
