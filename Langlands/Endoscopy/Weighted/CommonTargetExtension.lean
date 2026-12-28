import Langlands.Endoscopy.Weighted.CommonTargetLift
import Langlands.Endoscopy.Weighted.DiagramTargetOrigin

/-! # The normalized extension in endoscopic reference coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme GaloisPointComparison Principal TorusAbelianization
open LocalDuality GeometricLie LeviCoverIndexProof

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
local notation "Ω" => SeparableClosure F

namespace DiagramLevi.TargetChart
variable (T : C.TargetChart)

/-- The endoscopic abelianization uses the torus and cover of the diagram. -/
def choice (D : DiagramReference F) : AlgebraicFundamentalGroup.Choice F D.H :=
  ⟨D.U, D.u, D.maxU, D.Hder, D.Hsc, D.j, D.l, D.coverH⟩

/-- The character attached to a dual cycle is trivial on the given
simply connected cover of the endoscopic derived group. -/
theorem killsCover_of_parameter {W U V : Type*} [Group W] [CommGroup U] [CommGroup V]
    {L : TorusComplex W U V} {p : TorusComplex.Pairing (ambientComplex Ω (choice D)) L}
    {z : (W → U) × V} (hp : (ambient Ω (choice D)).HasParameter T.char p z) :
    T.KillsCover := by
  intro v
  apply (ambient Ω (choice D)).trivial_on_sc hp (IsLocallyConstant.const 1)
    (a := rationalPoints.map (D.l ≫ D.j) v) (h := pointExtend F Ω D.Hsc v)
  · exact fun σ => conjugate_pointExtend D.Hsc σ v
  · exact pointExtend_map (D.l ≫ D.j) v

/-- Pull an integral solution of the twisted Galois equation back to
the rational target space. -/
def origin : {o : P.L.X' // C.target o ∈ unramifiedUnit D.N} := by
  let x := Classical.choice P.L.Q.nonempty
  let b := DiagramCentralCocycle.targetOrigin (C.target_rational x)
  let h := T.exists_target x b.property.2
  exact ⟨h.choose, h.choose_spec.symm ▸ b.property.1⟩

/-- Extension at an origin with the subgroup transported from the
integral model of the endoscopic group. -/
def extensionAt (o : P.L.X') : ExtensionData P.L.Q where
  K := D.N.integralPoints.map T.equiv.toMonoidHom
  o := o
  χ := P.L.U.target.char
  trivial := by
    rintro _ ⟨a, ha, rfl⟩
    exact P.L.U.target.trivial _ (T.level a ha)

/-- The hyperspecial coset is exactly the integral locus of the chart. -/
theorem mem_coset_iff {o : P.L.X'} (ho : C.target o ∈ unramifiedUnit D.N) (x : P.L.X') :
    x ∈ (T.extensionAt o).coset ↔ C.target x ∈ unramifiedUnit D.N := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    change C.target (P.L.Q.left (T.equiv a) o) ∈ _
    rw [T.left]
    exact (unramifiedUnit D.N).mul_mem
      ((DiagramTorsionCoordinate.mem_integralPoints_iff D.H D.redH D.N D.redN a).mp ha) ho
  · obtain ⟨g, rfl⟩ := (P.L.Q.left_bijective o).2 x
    obtain ⟨a, rfl⟩ := T.equiv.surjective g
    intro hx
    rw [T.left] at hx
    have ha := (unramifiedUnit D.N).mul_mem hx ((unramifiedUnit D.N).inv_mem ho)
    rw [mul_inv_cancel_right] at ha
    exact ⟨_, ⟨a, (DiagramTorsionCoordinate.mem_integralPoints_iff D.H D.redH D.N D.redN a).mpr ha,
      rfl⟩, rfl⟩

/-- The extension normalized on the actual hyperspecial coset. -/
def extension : ExtensionData P.L.Q := T.extensionAt T.origin.val

theorem extension_eq {o : P.L.X'} (ho : C.target o ∈ unramifiedUnit D.N) :
    (T.extensionAt o).value = T.extension.value := by
  funext x
  exact T.extension.rebase ((T.mem_coset_iff T.origin.property o).mpr ho) x

theorem extension_one {x : P.L.X'} (hx : C.target x ∈ unramifiedUnit D.N) :
    T.extension.value x = 1 :=
  T.extension.value_of_mem ((T.mem_coset_iff T.origin.property x).mpr hx)

/-- Keep the original character and neighborhood of the identity while
normalizing its extension on the hyperspecial coset. -/
def normalized : UnramifiedLift P.L.Q :=
  { P.L.U.target with
    lift := T.extension.value
    left := T.extension.value_left }

/-- Checking a single integral coordinate suffices for equality of the
two functions on the entire twisted space. -/
theorem lift_eq_iff {o : P.L.X'} (ho : C.target o ∈ unramifiedUnit D.N) :
    P.L.U.target.lift = T.extension.value ↔ P.L.U.target.lift o = 1 := by
  constructor
  · intro h
    rw [h, T.extension_one ho]
  · intro h
    rw [← T.extension_eq ho]
    exact funext (P.L.U.target.lift_eq h)

end DiagramLevi.TargetChart
end Langlands.Endoscopy.Weighted.Unramified
