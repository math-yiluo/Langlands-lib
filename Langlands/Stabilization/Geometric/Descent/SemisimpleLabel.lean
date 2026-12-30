import Langlands.Stabilization.Geometric.Descent.MeasuredReduction

/-! # Semisimple orbital labels for measured rational descent -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)}

theorem Component.Semisimple.hasSemisimplePart_self {k : Type u} [Field k] [CharZero k]
    {C : Component k} {s : C.points} (hs : C.Semisimple s) : C.HasSemisimplePart s s := by
  refine ⟨hs, 1, ?_, Commute.one_right _, (mul_one _).symm⟩
  intro n ρ
  rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self]
  exact ⟨1, pow_one _⟩

namespace GlobalCentralTorus.Character.SS

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} (c : ζ.SS S)

private theorem self_part : Z.HasSemisimpleClass (Z.domain S) c.val c.val := by
  obtain ⟨i, s, he, h, _⟩ := c.property
  exact ⟨i, s, s, he, he, fun v => (h v).hasSemisimplePart_self⟩

/-- The orbit of the semisimple representative itself. -/
def asOrbital : ζ.OrbitalClass S := ⟨c.val, c, self_part c⟩

theorem semisimple_asOrbital {T : GeometricTests ζ S} (A : DistributionBasis ζ S T) :
    A.semisimple (A.orbital c.asOrbital) = c :=
  (A.semisimple_orbital c.asOrbital).trans (c.asOrbital.semisimpleClass_eq c (self_part c))

end GlobalCentralTorus.Character.SS

namespace Descent

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    {B : W.RawFamilies} {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}
    {e : A.Γ} {a : χ.OrbitalClass S}

theorem RationalFibre.BoundedRep.semisimple_mem_Γell {c : χ.SS S} {d : RationalFibre q c}
    {K : ∀ i, Levels (G.component i).G} (p : RationalFibre.BoundedRep K d)
    (A : DistributionBasis χ S T) : A.orbital c.asOrbital ∈ A.Γell := by
  refine ⟨c.asOrbital, ⟨p.i, p.s, p.s, p.semisimple.hasSemisimplePart_self,
    (elliptic_iff_isElliptic _ _ p.semisimple).mpr p.elliptic,
    ?_, (G.boundedOutside_iff p.i).mpr p.bounded⟩, rfl⟩
  change (⟨_, _⟩ : G.Points S) ∈ c.val
  rw [p.orbit_eq T.arch]
  exact q.globalKernel.mem_orbit _ _ _

namespace MeasuredOrbit

theorem SystemData.labelData (O : SystemData B h a)
    (hs : A.semisimple (A.orbital a) = A.semisimple e) : LabelData B h e where
  admissible := by rw [DistributionBasis.admissibleΓ, ← hs]; exact O.admissible
  projection i hi he := O.projection i hi (he.trans hs.symm)
  cover d hd := by
    let t : RationalFibre q (A.semisimple (A.orbital a)) := ⟨d.val, by rw [hs]; exact d.property⟩
    obtain ⟨p, X, I⟩ := O.cover t ⟨hd.some.reindex (d' := t) rfl⟩
    exact ⟨⟨a, hs, t, rfl, p, X, I⟩⟩

theorem LabelData.systemData (O : LabelData B h e)
    (hs : A.semisimple (A.orbital a) = A.semisimple e) : SystemData B h a where
  admissible := by rw [DistributionBasis.admissibleΓ, hs]; exact O.admissible
  projection i hi he := O.projection i hi (he.trans hs)
  cover t ht := by
    let d : RationalFibre q (A.semisimple e) := ⟨t.val, by rw [← hs]; exact t.property⟩
    obtain ⟨Y⟩ := O.cover d ⟨ht.some.reindex (d' := d) rfl⟩
    have hi : Y.t.val = t.val := Y.index
    let X := Y.X.relabel (b := a) (d := t) (Y.same.trans hs.symm) hi
    exact ⟨Y.p.reindex hi, X, Y.input.mem, Y.input.finite, Y.input.descent⟩

/-- One input at the semisimple orbit suffices for all labels over the class. -/
theorem labelData_iff : LabelData B h e ↔ SystemData B h (A.semisimple e).asOrbital :=
  ⟨fun O => O.systemData ((A.semisimple e).semisimple_asOrbital A),
   fun O => O.labelData ((A.semisimple e).semisimple_asOrbital A)⟩

theorem RationalFormula.eq_zero_of_semisimple_notMem
    {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {C : CoefficientFamilies.{0,0,0,0} A} {P : CoefficientSystem.{0,0,0,0} F}
    {W : P.Resolved} {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases} {e : A.Γ}
    (R : RationalFormula B h e) (he : A.orbital (A.semisimple e).asOrbital ∉ A.Γell) :
    C.aEll e = 0 ∧ C.aEndEll e = 0 :=
  R.eq_zero_of_no_boundedRep fun _ => ⟨fun p => he (p.semisimple_mem_Γell A)⟩

end MeasuredOrbit
end Descent
end Langlands.Stabilization.Geometric
