import Langlands.Weil.Archimedean
import Langlands.Endoscopy.Parameter.UnitaryExtensionGram
import Langlands.Endoscopy.Parameter.UnitaryExtensionReconstruction
import Langlands.Endoscopy.Parameter.LocalGL

/-! # The standard unitary embedding over the real Weil group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.Unitary
open Weil.Archimedean RealWeil Parameter Parameter.UnitaryExtension Shimura.KottwitzDual
open Matrix

/-- The complex Weil subgroup of the nonsplit real Weil group. -/
def H : Subgroup RealWeil := ofComplex.toMonoidHom.range

theorem mem_H (w : RealWeil) : w ∈ H ↔ w.parity = false := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨w.complexPart, RealWeil.ext rfl h.symm⟩

/-- The standard lift of conjugation, with the index proved using parity. -/
def jLift : Lift H where
  index := by
    apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    refine ⟨j, by rw [mem_H]; exact (by decide : true ≠ false), fun w => ?_⟩
    rw [mem_H, mem_H, parity_mul]
    change (Bool.xor w.parity true) = false ∨ w.parity = false
    cases w.parity <;> decide
  c := j
  outside := by rw [mem_H]; exact (by decide : true ≠ false)

def inc : ComplexWeil →* H := ofComplex.toMonoidHom.rangeRestrict

theorem j_action (z : ComplexWeil) : jLift.data.c (inc z) = inc (star z) := by
  apply Subtype.ext
  simp only [Lift.data, ConjugationData.ofLift, MulAut.conjNormal_symm_apply]
  change j⁻¹ * ofComplex z * j = ofComplex (star z)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, j_mul_ofComplex, star_star]

theorem j_square : jLift.data.d = inc (-1) := by
  apply Subtype.ext
  exact (pow_two j).trans j_sq

theorem conj_sq : Complex.conjAe * Complex.conjAe = 1 := by
  ext z
  simp

/-- The pinned action on the real points of the restriction of scalars. -/
def twistGL (N : ℕ) : MulAut (ComplexGL N) := glTwist Complex.conjAe N conj_sq

/-- Quasi-split real points in the signed antidiagonal model. -/
def groupU (N : ℕ) : Subgroup (ComplexGL N) where
  carrier := {g | twistGL N g = g}
  one_mem' := map_one _
  mul_mem' := fun {x y} hx hy => (map_mul _ x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' := fun {x} hx => (map_inv _ x).trans (congrArg Inv.inv hx)

abbrev UL (N : ℕ) := LGroup H jLift.index N
abbrev USection (N : ℕ) := Section H jLift.index N

/-- The action of the real Weil group on the two dual GL factors. -/
def swapAction (N : ℕ) : RealWeil →* MulAut (ComplexGL N × ComplexGL N) where
  toFun w := if w.parity then MulEquiv.prodComm else 1
  map_one' := rfl
  map_mul' x y := by
    rw [parity_mul]
    cases x.parity <;> cases y.parity <;> rfl

theorem swapAction_apply (N : ℕ) (w : RealWeil) :
    swapAction N w = if w.parity then MulEquiv.prodComm else 1 := rfl

abbrev ResL (N : ℕ) := SemidirectProduct (ComplexGL N × ComplexGL N) RealWeil (swapAction N)

/-- The pinned graph model of the embedding. -/
def graph (N : ℕ) : UL N →* ResL N :=
  SemidirectProduct.map ((MonoidHom.id _).prod (theta N).toMonoidHom) (MonoidHom.id _) (by
    intro w
    apply MonoidHom.ext
    intro x
    cases h : w.parity
    · simp [action, mem_H, h, swapAction_apply]
    · have ht : theta N (theta N x) = x := glTwist_glTwist _ _ _ x
      simp [action, mem_H, h, swapAction_apply, ht])

/-- Change the second basis so the dual map is `g ↦ (g, ᵗg⁻¹)` as in Mok (2.1.9). -/
def std (N : ℕ) : UL N →* ResL N :=
  (MulAut.conj (SemidirectProduct.inl (1, (signedAntidiagonalUnit N ℂ)⁻¹) : ResL N)).toMonoidHom.comp
    (graph N)

variable {N : ℕ}

theorem std_injective : Function.Injective (std N) := by
  intro x y h
  have he : graph N x = graph N y := (MulAut.conj _).injective h
  exact SemidirectProduct.ext (congrArg (fun a : ResL N => a.left.1) he)
    (congrArg (fun a : ResL N => a.right) he)

private theorem std_formula (g : ComplexGL N) (w : RealWeil) :
    std N ⟨g, w⟩ = ⟨(g, transposeInv N ℂ g) *
      (if w.parity then (signedAntidiagonalUnit N ℂ, (signedAntidiagonalUnit N ℂ)⁻¹)
       else (1, 1)), w⟩ := by
  let q : ComplexGL N × ComplexGL N := (1, (signedAntidiagonalUnit N ℂ)⁻¹)
  change (SemidirectProduct.inl q : ResL N) * (⟨(g, theta N g), w⟩ : ResL N) *
    (SemidirectProduct.inl q)⁻¹ = _
  rw [← map_inv]
  apply SemidirectProduct.ext
  · change q * swapAction N 1 (g, theta N g) * swapAction N (1 * w) q⁻¹ = _
    rw [map_one, MulAut.one_apply, one_mul]
    cases h : w.parity <;> simp [q, swapAction_apply, h, theta, twist_apply, mul_assoc]
  · change 1 * w * 1 = w
    simp

theorem std_complex (g : ComplexGL N) (z : ComplexWeil) :
    std N ⟨g, ofComplex z⟩ = ⟨(g, transposeInv N ℂ g), ofComplex z⟩ := by
  rw [std_formula]
  simp [show (ofComplex z).parity = false from rfl]

theorem std_j (g : ComplexGL N) :
    std N ⟨g, j⟩ = ⟨(g * signedAntidiagonalUnit N ℂ,
      transposeInv N ℂ g * (signedAntidiagonalUnit N ℂ)⁻¹), j⟩ := std_formula g j

/-- Standard base change on the actual source `ℂˣ`. -/
def restriction (s : USection N) : LHom .archimedean ComplexWeil N := s.restrict.comp inc

theorem std_restriction (s : USection N) (z : ComplexWeil) :
    (std N (s.hom (ofComplex z))).left.1 = restriction s z := by
  have h : s.hom (ofComplex z) = ⟨restriction s z, ofComplex z⟩ :=
    SemidirectProduct.ext rfl (s.proj _)
  rw [h, std_complex]

theorem std_parity (s : USection N) (h : 0 < N) :
    let ρ := restriction s
    let C := (s.hom j).left
    let A := signedAntidiagonalUnit N ℂ * C⁻¹
    C * theta N C = ρ (-1) ∧
    (∀ z : ComplexWeil, (ρ (star z)).valᵀ * A.val * (ρ z).val = A.val) ∧
    A.valᵀ = ((-1 : ℂ) ^ (N - 1)) • (A.val * (ρ (-1)).val) := by
  have r := Section.relations jLift s
  have a := (gram RealWeil H jLift N h s.restrict (s.hom jLift.c).left).mp r
  refine ⟨?_, fun z => ?_, ?_⟩
  · exact r.2.trans (congrArg s.restrict j_square)
  · have b := a.1 (inc z)
    rw [j_action] at b
    exact b
  · have b := a.2
    rw [j_square] at b
    exact b

/-- Bounded sections with finite dual centralizer. The fixed dual centre is finite here. -/
structure Discrete (N : ℕ) where
  pos : 0 < N
  param : USection N
  cont : Continuous (fun w => (param.hom w).left)
  bounded : BoundedOnWeil (fun w => (param.hom w).left)
  semisimple : SemisimpleOnWeil (fun z : ComplexWeil => restriction param z)
  finite : Set.Finite {g : ComplexGL N | ∀ w : RealWeil,
    SemidirectProduct.inl g * param.hom w = param.hom w * SemidirectProduct.inl g}

/-- An actual representative for the complex correspondence. -/
def Discrete.image (d : Discrete N) : LRep .archimedean ComplexWeil N := by
  refine ⟨restriction d.param, d.semisimple, d.cont.comp ofComplex.continuous, ?_⟩
  intro i k
  refine ⟨MvPolynomial.C ((1 : ComplexGL N).val i k), fun t => ?_⟩
  simp [deligneIn]

theorem Discrete.tempered (d : Discrete N) : TemperedL d.image :=
  d.bounded.of_isClosed_subset isClosed_closure (closure_mono (by
    rintro _ ⟨z, rfl⟩
    exact ⟨ofComplex z, rfl⟩))

/-- Angular characters in strictly decreasing order, with Mok's untwisted parity. -/
def HasWeights (s : USection N) (m : Fin N → ℤ) : Prop :=
  StrictAnti m ∧ (∀ i, Even (m i - ((N - 1 : ℕ) : ℤ))) ∧
    ∃ b : ComplexGL N, ∀ z : ComplexWeil,
      (b * restriction s z * b⁻¹).val =
        diagonal (fun i => ((z : ℂ) / ‖(z : ℂ)‖) ^ m i)

/-- The discrete restriction input for the principal series realization. -/
def DiscreteRestrictionStatement : Prop :=
  ∀ (N : ℕ) (d : Discrete N), ∃ m, HasWeights d.param m

end Langlands.Endoscopy.Real.Unitary
