import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints
import Langlands.Shimura.Unitary.UnitaryLocalPoints

/-! # Unitary points of the centralizer algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.AlgebraInvolution
open Langlands.CentralSimple

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A) (γ : σ.similitudes)
  (R : Type*) [CommRing R] [Algebra k R] [Module.Flat k R]

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "g" => σ.underlyingUnit γ
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "AR" => R ⊗[k] A
local notation "BR" => R ⊗[k] B
local notation "s" => σ.baseChange R
local notation "t" => (τ).baseChange R

/-- The unitary centralizer of the scalar extension of the underlying unit. -/
abbrev diagonalUnitaryCentralizer : Subgroup ARˣ :=
  (s).unitary ⊓ Subgroup.centralizer {extendUnit R g}

private theorem unitary_iff_inclusion (v : BRˣ) :
    v ∈ (t).unitary ↔ Units.map (σ.similitudeCentralizerInclusion γ R).toMonoidHom v ∈
      (s).unitary := by
  rw [mem_unitary_iff, mem_unitary_iff,
    ← (σ.similitudeCentralizerInclusion_injective γ R).eq_iff (a := v.val * t v.val),
    _root_.map_mul, _root_.map_one, similitudeCentralizerInclusion_involution]
  rfl

/-- Unitary points of the centralizer algebra are precisely the diagonal unitary
centralizer after flat scalar extension. -/
def unitaryCentralizerPointsEquiv : (t).unitary ≃* σ.diagonalUnitaryCentralizer γ R := by
  let e := baseChangeElementCentralizerUnits (F := k) R g
  have he (v : BRˣ) : v ∈ (t).unitary ↔ (e v).val ∈ (s).unitary := by
    rw [unitary_iff_inclusion, baseChangeElementCentralizerUnits_val]
    rfl
  refine MulEquiv.ofBijective ((Subgroup.subtype _).comp
    ((e.toMonoidHom).comp (t).unitary.subtype) |>.codRestrict (σ.diagonalUnitaryCentralizer γ R)
      (fun z => ⟨(he _).1 z.property, (e z.val).property⟩)) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply e.injective
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  · intro x
    obtain ⟨v, hv⟩ := e.surjective ⟨x.val, x.property.2⟩
    have h : v ∈ (t).unitary := (he v).2 (by rw [hv]; exact x.property.1)
    have hx := congrArg Subtype.val hv
    exact ⟨⟨v, h⟩, Subtype.ext hx⟩

@[simp] theorem unitaryCentralizerPointsEquiv_val (x : (t).unitary) :
    (σ.unitaryCentralizerPointsEquiv γ R x).val =
      Units.map (σ.similitudeCentralizerInclusion γ R).toMonoidHom x.val :=
  baseChangeElementCentralizerUnits_val (F := k) R g x.val

variable {R} {T : Type*} [CommRing T] [Algebra k T] [Module.Flat k T]

/-- The centralizer identification is natural on the underlying algebra units. -/
theorem unitaryCentralizerPointsEquiv_naturality (f : R →ₐ[k] T) (x : (t).unitary) :
    (σ.unitaryCentralizerPointsEquiv γ T ((τ).unitaryMap f x)).val =
      Units.map (changeCoefficients f).toMonoidHom
        (σ.unitaryCentralizerPointsEquiv γ R x).val := by
  apply Units.ext
  change (σ.similitudeCentralizerInclusion γ T) (changeCoefficients f (x.val : BR)) =
    changeCoefficients f ((σ.similitudeCentralizerInclusion γ R) (x.val : BR))
  generalize (x.val : BR) = z
  induction z using TensorProduct.inductionOn with
  | tmul r b => rfl
  | add y z hy hz => simp only [_root_.map_add, hy, hz]

/-- A commutative centralizer algebra stays commutative on all flat tests. -/
theorem commute_of_diagonal_centralizer (hc : ∀ a b : B, a * b = b * a)
    {x y : AR} (hx : Commute (extendUnit R g).val x) (hy : Commute (extendUnit R g).val y) :
    Commute x y := by
  let : CommRing B := { (B).toRing with mul_comm := hc }
  let e := baseChangeElementCentralizer (F := k) R (g : A)
  let C := Subalgebra.centralizer R {((1 : R) ⊗ₜ[k] (g : A))}
  have h (z : AR) (hz : Commute (extendUnit R g).val z) : z ∈ C := by
    refine (Subalgebra.mem_centralizer_iff _).2 ?_
    rintro _ rfl
    exact hz.eq
  let u : C := ⟨x, h x hx⟩
  let v : C := ⟨y, h y hy⟩
  have huv : u * v = v * u := by
    apply e.symm.injective
    rw [_root_.map_mul, _root_.map_mul]
    exact mul_comm (e.symm u : BR) (e.symm v)
  exact congrArg (fun z : C => z.val) huv

end Langlands.Shimura.AlgebraInvolution
