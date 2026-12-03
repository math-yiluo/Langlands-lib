import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Filtration.RepresentationLength

/-! # A quotient supported on a single central eigenspace -/

noncomputable section

namespace Langlands.CentralEigenspaceSplitting

open Polynomial

universe uK uG uV uW

variable {k : Type uK} [Field k] {G : Type uG} [Group G]
  {A : Rep.{uV} k G} {n : ℕ} (s : ObjectRepFiltration A n) (z : G)
  (hz : ∀ g, z * g = g * z) (c : Fin n → k) (hc : Function.Injective c)
  (hgrades : ∀ j v, (s.gradedRepresentation j).ρ z v = c j • v)
  {W : Type uW} [AddCommGroup W] [Module k W] {τ : Representation k G W}

include s hc hgrades in
/-- A surjective intertwiner to a representation of scalar `c i` is already
surjective on the `c i` eigenspace. The graded pieces can have arbitrary length. -/
theorem surjective_comp_eigenSubrepInclusion (i : Fin n)
    (q : A.ρ.IntertwiningMap τ) (hq : Function.Surjective q)
    (hτ : ∀ v, τ z v = c i • v) :
    Function.Surjective (q.comp (subrepInclusion (eigenSubrep A.ρ z hz (c i)))) := by
  intro v
  obtain ⟨w, rfl⟩ := hq v
  let p := Lagrange.basis Finset.univ c i
  let x := aeval (A.ρ z) p w
  have hx : x ∈ eigenSubrep A.ρ z hz (c i) :=
    aeval_basis_mem_eigenspace (A.ρ z) c (aeval_nodal_eq_zero s z c hgrades) i w
  refine ⟨⟨x, hx⟩, ?_⟩
  change q (aeval (A.ρ z) p w) = q w
  rw [intertwining_aeval q z p w, Module.End.aeval_apply_of_mem_apply_eq_smul (hτ (q w))]
  rw [show p.eval (c i) = 1 from Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i), one_smul]

private theorem injective_of_surjective_of_repLength_eq {V : Type uV}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (q : ρ.IntertwiningMap τ) (hq : Function.Surjective q)
    (hlen : repLength ρ = repLength τ) (hfinite : repLength τ ≠ ⊤) :
    Function.Injective q := by
  let j := subrepInclusion q.ker
  have hx : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap :=
    Submodule.range_subtype _
  have h := repLength_eq_add_of_exact j q (Submodule.injective_subtype _) hq hx
  have hz : repLength q.ker.toRepresentation = 0 := by
    apply ENat.add_right_injective_of_ne_top hfinite
    calc
      repLength τ + repLength q.ker.toRepresentation =
        repLength q.ker.toRepresentation + repLength τ := add_comm _ _
      _ = repLength ρ := h.symm
      _ = repLength τ + 0 := hlen.trans (add_zero _).symm
  have hzero := repLength_eq_zero_iff.mp hz
  rw [injective_iff_map_eq_zero]
  intro v hv
  exact congrArg Subtype.val (hzero.elim (⟨v, hv⟩ : q.ker.toSubmodule) 0)

/-- If the corresponding grade has the same finite length as the scalar quotient,
the restricted quotient map is an equivalence. -/
def equivOfSurjectiveCompEigenSubrepInclusion (i : Fin n)
    (q : A.ρ.IntertwiningMap τ) (hq : Function.Surjective q)
    (hτ : ∀ v, τ z v = c i • v)
    (hlen : repLength (s.gradedRepresentation i).ρ = repLength τ)
    (hfinite : repLength τ ≠ ⊤) :
    (eigenSubrep A.ρ z hz (c i)).toRepresentation.Equiv τ :=
  let p := q.comp (subrepInclusion (eigenSubrep A.ρ z hz (c i)))
  have hs : Function.Surjective p := surjective_comp_eigenSubrepInclusion s z hz c hc hgrades i q hq hτ
  p.ofBijective ⟨injective_of_surjective_of_repLength_eq p hs
    ((repLength_congr (eigenEquivGraded s z hz c hc hgrades i)).trans hlen) hfinite, hs⟩

end Langlands.CentralEigenspaceSplitting
