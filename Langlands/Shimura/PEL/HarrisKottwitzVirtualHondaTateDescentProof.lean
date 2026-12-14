import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateDescent
import Langlands.Algebra.CyclicSemilinearFixedSpan
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Fixed bases and descent of an algebra action -/

set_option autoImplicit false
open Langlands.BaseChange

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem separator {L J : Type} [Field L] [CharZero L] [Field J] [Algebra L J]
    (σ : J ≃ₐ[L] J) (r : ℕ) (h : IsCyclicAlgebra σ r) :
    ∃ a : J, Pairwise fun i j : Fin r => IsUnit ((σ ^ (i : ℕ)) a - (σ ^ (j : ℕ)) a) := by
  have := h.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element L J
  have ad : Algebra.adjoin L ({a} : Set J) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic (R := L) x), ha]
    rfl
  refine ⟨a, fun i j hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e => hij ?_)⟩
  have he : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
    have hhom : (σ ^ (i : ℕ)).toAlgHom = (σ ^ (j : ℕ)).toAlgHom :=
      AlgHom.ext_of_adjoin_eq_top ad (fun _ hx => hx ▸ e)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun hhom x
  exact Fin.ext (pow_injOn_Iio_orderOf (by change i.val < _; rw [h.2.2.2.1]; exact i.isLt)
    (by change j.val < _; rw [h.2.2.2.1]; exact j.isLt) he)

theorem virtualCyclicDescent {L J V C : Type} [Field L] [CharZero L] [Field J]
    [Algebra L J] [AddCommGroup V] [Module J V] [Module L V] [IsScalarTower L J V]
    [FiniteDimensional J V] [Ring C] [Algebra L C] (σ : J ≃ₐ[L] J) (r : ℕ)
    (D : AddMonoid.End V) (F : C →ₐ[L] Module.End J V) :
    VirtualCyclicDescentStatement σ r D F := by
  classical
  intro h hD semi hi comm
  obtain ⟨a, ha⟩ := separator σ r h
  have hs := Langlands.span_cyclicSemilinear_fixed_eq_top (σ.toRingEquiv : RingAut J) D h.pos hD
    semi a (by simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, AlgEquiv.coe_toRingEquiv] using ha)
  obtain ⟨I, sub, span, li⟩ := exists_linearIndependent J {x : V | D x = x}
  let b := Module.Basis.mk li (by rw [Subtype.range_coe, span, hs])
  have fixed (i : I) : D (b i) = b i := by simpa [b] using (show D i.val = i.val from sub i.property)
  let := @Fintype.ofFinite I (Module.Finite.finite_basis b)
  let S := Submodule.span L (Set.range b)
  have mem (x : V) : x ∈ S ↔ D x = x := by
    unfold S
    rw [b.mem_span_iff_repr_mem L]
    have eq : D x = ∑ i, σ (b.repr x i) • b i := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      simp only [semi, fixed]
    rw [eq]
    constructor
    · intro hx
      have H (i : I) : σ (b.repr x i) = b.repr x i := by
        obtain ⟨c, hc⟩ := hx i
        rw [← hc, σ.commutes]
      simpa only [H] using b.sum_repr x
    · intro hx i
      apply h.2.2.2.2
      have hh := congrArg (fun y => b.repr y i) hx
      simpa only [b.repr_sum_self] using hh
  let t (c : C) : Module.End L S := ((F c).restrictScalars L).restrict fun x hx =>
    (mem _).mpr ((comm c x).trans (congrArg (F c) ((mem x).mp hx)))
  let G : C →ₐ[L] Module.End L S :=
    { toFun := t
      map_zero' := by ext x; change F 0 _ = 0; simp
      map_one' := by ext x; change F 1 _ = _; simp
      map_add' := by intro x y; ext z; change F (x + y) _ = F x _ + F y _; simp
      map_mul' := by intro x y; ext z; change F (x * y) _ = F x (F y _); simp
      commutes' := by intro x; ext z; change F (algebraMap L C x) z.val = x • z.val; rw [F.commutes]; rfl }
  have fd := Module.Finite.of_basis (b.restrictScalars L)
  refine ⟨S, mem, fd, ?_, G, ?_, fun _ _ => rfl⟩
  · exact (Module.finrank_eq_card_basis (b.restrictScalars L)).trans
      (Module.finrank_eq_card_basis b).symm
  · intro c d hcd
    apply hi
    apply b.ext
    intro i
    exact congrArg Subtype.val (LinearMap.congr_fun hcd ⟨b i, (mem _).mpr (fixed i)⟩)

end Langlands.Shimura.PEL.KottwitzPointCount
