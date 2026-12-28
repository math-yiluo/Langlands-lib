import Langlands.Endoscopy.Data.Localization
import Langlands.Stabilization.Elliptic.DualModel
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # Local central adjustments of the global endoscopic element

Kaletha, *Global rigid inner forms*, §4.2. Use local triviality of the
connecting class to replace the endoscopic element by one commuting with
the localized extension. No simultaneous global coboundary is needed.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Generic Parameter Data

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}

/-- All dual central elements act semisimply in the matrix realization. -/
def CenterSemisimple (L : MatrixLGroup W) : Prop :=
  ∀ z ∈ Data.center L, Module.End.IsSemisimple (Matrix.toLin' z.val)

omit [TopologicalSpace W] in
theorem CenterSemisimple.weilPullback (h : CenterSemisimple L) {V : Type v} [Group V]
    (f : V →* W) : CenterSemisimple (L.weilPullback f) := by
  intro z hz
  rw [center_weilPullback] at hz
  exact h z hz

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
  Langlands.Stabilization.Elliptic in
/-- In the global dual model the center lies in each diagonalizable dual torus. -/
theorem centerSemisimple_of_model {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {M : MatrixLGroup Gal(AlgebraicClosure F/F)} (m : DualModel F G M) : CenterSemisimple M := by
  intro z hz
  let a := chosenChoice F G hG
  obtain ⟨_, hle, ⟨p, d, he⟩, hcent, _⟩ := m.isDual a
  have hm : z ∈ (m.embed a).range := by
    rw [← hcent]
    exact ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun x hx =>
      Subgroup.mem_centralizer_iff.mp hz.2 x (hle hx)⟩
  obtain ⟨t, rfl⟩ := hm
  apply (Langlands.BaseChange.isSemisimple_toLin'_conj_iff p⁻¹ _).mp
  rw [inv_inv]
  change Langlands.BaseChange.IsSemisimpleMatrix ((p * m.embed a t * p⁻¹).val)
  rw [he]
  exact Langlands.BaseChange.isSemisimple_toLin'_diagonal _

/-- A central multiplier making the local element commute with the entire
endoscopic extension, including the Weil action. -/
structure CentralAdjustment (D : StandardEndoscopicDatum L) where
  multiplier : ComplexGL L.untwisted.n
  central : multiplier ∈ Data.center L.untwisted.toMatrixLGroup
  fixed : ∀ x ∈ D.group, Commute (multiplier * D.s) x.1

namespace CentralAdjustment

variable (D : StandardEndoscopicDatum L)

/-- With the convention `c(w) = z w(z)⁻¹` the multiplier is `z⁻¹`. -/
theorem nonempty : Nonempty (CentralAdjustment D) := by
  obtain ⟨z, hz, h⟩ := D.cohomologous
  refine ⟨z⁻¹, (Data.center L.untwisted.toMatrixLGroup).inv_mem hz, ?_⟩
  intro x hx
  have he := congrArg Prod.fst (D.conj x hx)
  change D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 at he
  rw [h x (D.le hx), Pi.one_apply, one_mul] at he
  change z⁻¹ * D.s * x.1 = x.1 * (z⁻¹ * D.s)
  calc
    _ = z⁻¹ * (D.s * x.1 * D.s⁻¹) * D.s := by group
    _ = _ := by rw [he]; group

variable {D} (c : CentralAdjustment D)

/-- The adjusted semisimple element. -/
def element := c.multiplier * D.s

theorem element_mem : c.element ∈ L.untwisted.dual := by
  have hs : D.s * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual := D.s_mem
  rw [inv_one, mul_one] at hs
  exact L.untwisted.dual.mul_mem c.central.1 hs

theorem element_semisimple (h : CenterSemisimple L) :
    Module.End.IsSemisimple (Matrix.toLin' c.element.val) := by
  have hs : D.s * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual := D.s_mem
  rw [inv_one, mul_one] at hs
  have hcomm := (Subgroup.mem_centralizer_iff.mp c.central.2 D.s hs).symm
  change Module.End.IsSemisimple (Matrix.toLin' (c.multiplier.val * D.s.val))
  rw [Matrix.toLin'_mul]
  apply Module.End.IsSemisimple.mul_of_commute _ (h _ c.central) D.semisimple
  change Matrix.toLin' c.multiplier.val ∘ₗ Matrix.toLin' D.s.val =
    Matrix.toLin' D.s.val ∘ₗ Matrix.toLin' c.multiplier.val
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  exact congrArg (fun x : ComplexGL L.untwisted.n => Matrix.toLin' x.val) hcomm

theorem centralizer_eq : {g | g ∈ L.untwisted.dual ∧ c.element * g = g * c.element} =
    {g | g ∈ L.untwisted.dual ∧ D.s * g = g * D.s} := by
  ext g
  simp only [Set.mem_ofPred_eq, element]
  apply and_congr_right
  intro hg
  rw [← mul_assoc g, Subgroup.mem_centralizer_iff.mp c.central.2 g hg,
    mul_assoc, mul_assoc, mul_right_inj]

/-- The extension and its inclusion are retained. The adjusted element has
literally trivial commutator cocycle. -/
def datum (h : CenterSemisimple L) : StandardEndoscopicDatum L where
  group := D.group
  le := D.le
  isClosed := D.isClosed
  s := c.element
  s_mem := by
    change c.element * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual
    rw [inv_one, mul_one]
    exact c.element_mem
  semisimple := c.element_semisimple h
  dual_eq := by rw [D.dual_eq, c.centralizer_eq]
  split := D.split
  cocycle := 1
  isCocycle := ⟨continuous_const, fun _ => (Data.center L.untwisted.toMatrixLGroup).one_mem, fun x _ w => by simp⟩
  cohomologous := ⟨1, (Data.center L.untwisted.toMatrixLGroup).one_mem, fun x _ => by simp⟩
  conj x hx := by
    apply Prod.ext
    · change c.element * x.1 * c.element⁻¹ = 1 * x.1
      rw [show c.element * x.1 = x.1 * c.element from c.fixed x hx, mul_inv_cancel_right, one_mul]
    · simp

theorem datum_dual (h : CenterSemisimple L) : (c.datum h).dual = D.dual := rfl

/-- Two adjustments differ by a central element fixed by the local extension. -/
theorem ratio_fixed (b : CentralAdjustment D) (x) (hx : x ∈ D.group) :
    Commute (c.multiplier * b.multiplier⁻¹) x.1 := by
  have he : c.multiplier * b.multiplier⁻¹ = (c.multiplier * D.s) * (b.multiplier * D.s)⁻¹ := by group
  rw [he]
  exact (c.fixed x hx).mul_left (b.fixed x hx).inv_left

end CentralAdjustment

variable {V : Type w} {Wv : V → Type v} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {f : ∀ i, Wv i →ₜ* W} (D : GlobalStandardEndoscopicDatum L f)

/-- Independent local choices, using only the local cohomology conditions of `D`. -/
def localAdjustment (i : V) : CentralAdjustment (D.localizeStandard i) :=
  (CentralAdjustment.nonempty _).some

end Langlands.Endoscopy.Rigid.Global
