import Langlands.Endoscopy.Real.ProductRealMarkingDifferential
import Langlands.Endoscopy.Real.RealEllipticTwistedInvariantProof

/-! # A marked action from reflection in the last real rotation plane -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EvenOrthogonal (full special)
open EllipticPlanes EllipticCohomology
variable {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}

namespace EllipticPlanes.ComplexChart

/-- The real isometry extending to the exchange of the distinguished pair. -/
def realMirror (E : ComplexChart e) : full m d :=
  ((realEllipticTwistedInvariant m d z e E).1 1).exists.choose

variable (E : ComplexChart e)

theorem realizes_realMirror : E.Realizes E.realMirror 1 :=
  ((realEllipticTwistedInvariant m d z e E).1 1).exists.choose_spec.2

theorem realMirror_sq : E.realMirror * E.realMirror = 1 := by
  have h := E.realizes_realMirror
  rw [Realizes,map_one,twisted,map_one,one_mul] at h
  have h' : ExtendsReal E.mirror E.realMirror := h
  have hm : E.mirror * E.mirror = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply E.coord.injective
    change E.coord (E.mirror.val (E.mirror.val x)) = E.coord x
    rw [mirror_apply,mirror_apply]
    exact (lastSwap m).left_inv _
  have hh := h'.mul h'
  rw [hm] at hh
  exact hh.unique (fun _ => rfl)

theorem realMirror_rotate (u : CompactElliptic m) :
    E.realMirror * e.rotate u = e.rotate (compactReflection m u) * E.realMirror := by
  have h := E.realizes_realMirror
  rw [Realizes,map_one,twisted,map_one,one_mul] at h
  have h' : ExtendsReal E.mirror E.realMirror := h
  have ht : includeCircle m (compactReflection m u) = theta m (includeCircle m u) := by
    funext i
    cases i with
    | some i => rfl
    | none => exact map_inv Circle.toUnits _
  have hr := h'.mul (show ExtendsReal _ _ from E.rotate_real u)
  rw [E.mirror_rotate,← ht] at hr
  exact hr.unique ((show ExtendsReal _ _ from E.rotate_real (compactReflection m u)).mul h')

/-- The splitting of the component projection defined by the chart reflection. -/
def mirrorComponent (E : ComplexChart e) : ℤˣ →* full m d where
  toFun a := if a = 1 then 1 else E.realMirror
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl|rfl <;>
      rcases Int.units_eq_one_or b with rfl|rfl <;> simp [realMirror_sq]

@[simp] theorem mirrorComponent_neg : E.mirrorComponent (-1) = E.realMirror := by
  simp [mirrorComponent]

theorem det_mirrorComponent (a : ℤˣ) : (EvenOrthogonal.det m d (E.mirrorComponent a)).val =
    ((a : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or a with rfl|rfl
  · simp
  · rw [mirrorComponent_neg,E.det_realizes E.realizes_realMirror]
    simp

end EllipticPlanes.ComplexChart

namespace ProductGlobalization.Cartan
open TorusCocycle

open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
variable {s : Shape} {hn : s.NO = 2 * (m + 1)}

/-- The signed move inverting just the distinguished plane of the ordered chart. -/
def mirrorMove (hn : s.NO = 2 * (m + 1)) : Move s :=
  (1,fun i => decide (i = chamberOrder hn none))

theorem mirrorMove_planes : planeSigns hn (mirrorMove hn) z = z := by
  funext i
  simp [planeSigns,planeOrder,mirrorMove]

theorem mirrorMove_circle (t : Torus s) :
    circleSubstitution (mirrorMove hn) t ∘ chamberOrder hn = compactReflection m (t ∘ chamberOrder hn) := by
  funext i
  cases i <;> simp [circleSubstitution,mirrorMove,compactReflection]

namespace Frame.RotationModel

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {F : Frame R 𝔥 P s} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

/-- Use the compact Cartan to identify the full group with the norm-one slice. -/
def groupIso (M : F.RotationModel hc ht hn e) : G ≃* special m d :=
  (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.toMulEquiv.trans M.iso

/-- Pull the conjugation action of the chart reflection back through the rotation model. -/
def mirrorAction (M : F.RotationModel hc ht hn e) (E : ComplexChart e) : ℤˣ →* MulAut G :=
  (MulAut.congr M.groupIso.symm).toMonoidHom.comp
    ((MulAut.conjNormal (H := special m d)).comp E.mirrorComponent)

theorem mirrorAction_apply (a : ℤˣ) (g : G) :
    (M.groupIso (M.mirrorAction E a g)).val =
      E.mirrorComponent a * (M.groupIso g).val * (E.mirrorComponent a)⁻¹ := by
  let σ := MulAut.conjNormal (H := special m d) (E.mirrorComponent a)
  change (M.groupIso (M.groupIso.symm (σ (M.groupIso g)))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem mirrorAction_preserves (hind : LinearIndependent ℝ F.form) :
    F.PreservesMarking hn z (M.mirrorAction E (-1)) := by
  intro t
  obtain ⟨y,hy⟩ := F.toTorus_surjective hc ht hind
    (circleSubstitution (mirrorMove hn) (F.toTorus hc ht t))
  refine ⟨y,mirrorMove hn,?_,?_,mirrorMove_planes⟩
  · apply M.groupIso.injective
    apply Subtype.ext
    rw [mirrorAction_apply,ComplexChart.mirrorComponent_neg]
    change E.realMirror * (M.iso t.val).val * E.realMirror⁻¹ = (M.iso y.val).val
    rw [M.on_cartan,M.on_cartan]
    change E.realMirror * e.rotate (F.toTorus hc ht t ∘ chamberOrder hn) * E.realMirror⁻¹ =
      e.rotate (F.toTorus hc ht y ∘ chamberOrder hn)
    rw [hy,mirrorMove_circle,E.realMirror_rotate,mul_inv_cancel_right]
  · rw [← F.coords_toTorus hc ht,hy,coords_circleSubstitution,F.coords_toTorus]

theorem mirrorAction_continuous (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (a : ℤˣ) :
    Continuous (M.mirrorAction E a : G → G) := by
  have h₁ : Continuous M.groupIso := hm.comp (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.continuous
  have h₂ : Continuous M.groupIso.symm := (R.fullSliceEquiv (compact_zeroGroup hc ht)).continuous.comp hm'
  have h₃ : Continuous (MulAut.conjNormal (H := special m d) (E.mirrorComponent a) :
      special m d → special m d) := by
    apply continuous_induced_rng.mpr
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact h₂.comp (h₃.comp h₁)

theorem mirrorAction_marked (hind : LinearIndependent ℝ F.form)
    (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) :
    F.MarkingAction hn z (M.mirrorAction E) :=
  MarkingAction.of_continuous (M.mirrorAction_continuous E hm hm' (-1)) (M.mirrorAction_preserves E hind)

end Frame.RotationModel
end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
