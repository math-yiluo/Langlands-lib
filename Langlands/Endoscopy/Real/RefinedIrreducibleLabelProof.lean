import Langlands.Endoscopy.Real.RefinedIrreducibleLabelStatement
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.IrreducibleLine
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Invariants

/-! # Irreducible refined labels and their dual traces -/

namespace Langlands.Endoscopy.Real

universe d t a v

variable {D : Type d} [Group D] {C : Type t} [CommGroup C] {A : Type a} [Group A]
    {p : D →* C} {q : C →* A} {η : q.ker →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ D V}

/-- A vector of the prescribed weight is fixed by `ker p`, and normality makes
the space fixed by this kernel a subrepresentation. -/
private theorem ker_le_of_contains (hR : R.IsIrreducible) (h : ContainsKernelLabel p q η R) :
    p.ker ≤ R.asGroupHom.ker := by
  obtain ⟨x, hx, he⟩ := h
  let W : Subrepresentation R :=
    ⟨Representation.invariants (R.comp p.ker.subtype),
      fun g _ hv => R.le_comap_invariants p.ker g hv⟩
  have hxW : x ∈ W.toSubmodule := by
    intro g
    have hg : p g.val = 1 := g.property
    have hq : q (p g.val) = 1 := by rw [hg, map_one]
    change R g.val x = x
    rw [he ⟨g.val, hq⟩]
    change (η ⟨p g.val, hq⟩ : ℂ) • x = x
    rw [show (⟨p g.val, hq⟩ : q.ker) = 1 from Subtype.ext hg, map_one, Units.val_one, one_smul]
  have htop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left fun hb => by
    rw [hb] at hxW
    exact hx hxW
  intro g hg
  apply Units.ext
  apply LinearMap.ext
  intro y
  have hy : y ∈ W.toSubmodule := by rw [htop]; exact Submodule.mem_top
  exact (Representation.mem_invariants _ y).mp hy ⟨g, hg⟩

variable [FiniteDimensional ℂ V]

/-- The determinant of the descended action recovers its scalar on the line. -/
private theorem exists_inflated_label (hp : Function.Surjective p) (hR : R.IsIrreducible)
    (h : ContainsKernelLabel p q η R) :
    ∃ ρ : ComponentExtension q η,
      Nonempty (Representation.Equiv R (Langlands.characterRepresentation (ρ.val.comp p))) := by
  have hk := ker_le_of_contains hR h
  let S := Clifford.descendRepresentation p hp R hk
  have hS : S.IsIrreducible := by
    apply (Clifford.isIrreducible_comp_iff_of_surjective p hp S).mp
    rw [show S.comp p = R from Clifford.descendRepresentation_comp p hp R hk]
    exact hR
  have hdim := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S
  let χ := (Units.map (LinearMap.det : Module.End ℂ V →* ℂ)).comp S.asGroupHom
  have hscalar (g : D) (y : V) : R g y = (χ (p g) : ℂ) • y := by
    change R g y = LinearMap.det (S (p g)) • y
    rw [show S (p g) = R g from Clifford.descendRepresentation_apply p hp R hk g]
    obtain ⟨c, hc, -⟩ := (R g).existsUnique_eq_smul_id_of_finrank_eq_one hdim
    rw [hc, LinearMap.det_smul, hdim, pow_one, LinearMap.det_id, mul_one]
    rfl
  obtain ⟨x, hx, he⟩ := h
  have hres : χ.comp q.ker.subtype = η := by
    ext k
    obtain ⟨g, hg⟩ := hp k.val
    have hq : q (p g) = 1 := by rw [hg]; exact k.property
    have he' : R g x = (η ⟨p g, hq⟩ : ℂ) • x := he ⟨g, hq⟩
    rw [hscalar, show (⟨p g, hq⟩ : q.ker) = k from Subtype.ext hg, hg] at he'
    exact smul_left_injective ℂ hx he'
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  refine ⟨⟨χ, hres⟩, ⟨{ toLinearEquiv := e.symm, isIntertwining' := ?_ }⟩⟩
  intro g
  ext y
  change e.symm (R g y) = (χ (p g) : ℂ) • e.symm y
  rw [hscalar, map_smul]

/-- For each scalar extension, its inflated model gives both containment and
the value of the contragredient character at the inverse. -/
private theorem label_of_equiv (ρ : ComponentExtension q η)
    (h : Nonempty (Representation.Equiv R (Langlands.characterRepresentation (ρ.val.comp p)))) :
    R.IsIrreducible ∧ ContainsKernelLabel p q η R ∧
      ∀ r : D, R.dual.character r⁻¹ = (ρ.val (p r) : ℂ) := by
  obtain ⟨e⟩ := h
  refine ⟨R.isIrreducible_of_complex_finrank_eq_one
    (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)), ?_, ?_⟩
  · let f := e.toLinearEquiv.symm
    refine ⟨f 1, (map_ne_zero_iff f f.injective).mpr one_ne_zero, ?_⟩
    intro g
    have hg : ρ.val (p g.val) = η ⟨p g.val, g.property⟩ :=
      DFunLike.congr_fun ρ.property ⟨p g.val, g.property⟩
    have hi : f ((ρ.val (p g.val) : ℂ) • (1 : ℂ)) = R g.val (f 1) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g.val 1
    rw [← hi, hg, map_smul]
  · intro r
    rw [Representation.char_dual, inv_inv, Representation.char_iso e]
    change LinearMap.trace ℂ ℂ ((ρ.val (p r) : ℂ) • (1 : Module.End ℂ ℂ)) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Irreducible refined labels containing the pullback character are classified
by scalar extensions, with dual trace at the inverse equal to the extension value. -/
theorem refinedIrreducibleLabel : RefinedIrreducibleLabelStatement.{d, t, a, v} := by
  intro D _ C _ A _ p hp q η V _ _ _ R
  refine ⟨⟨?_, ?_⟩, fun ρ he => label_of_equiv ρ he⟩
  · rintro ⟨hR, h⟩
    obtain ⟨ρ, he⟩ := exists_inflated_label hp hR h
    refine ⟨ρ, he, ?_⟩
    intro σ hs
    apply Subtype.ext
    ext c
    obtain ⟨g, rfl⟩ := hp c
    exact ((label_of_equiv σ hs).2.2 g).symm.trans ((label_of_equiv ρ he).2.2 g)
  · rintro ⟨ρ, he, -⟩
    obtain ⟨hR, h, -⟩ := label_of_equiv ρ he
    exact ⟨hR, h⟩

end Langlands.Endoscopy.Real
