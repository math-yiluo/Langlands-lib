import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Component-indexed spectral terms of a global pair

The two families of linear forms `f ↦ f_G(ψ, x)` and `f ↦ f'_G(ψ, x)` attached to
a global pair `(G, ψ)` and indexed by the global component group `𝒮_ψ`, together
with the signed sums over a set of components that occur in the global identities
of Arthur, *The endoscopic classification of representations*, (4.5.13), (4.5.16),
(5.2.8), (5.2.13), (6.4.2), and of Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, (5.7.14), (5.7.23), (6.2.2),
(6.2.10), (7.4.5), (7.4.6). -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe s h x

/-- The spectral terms of one global pair `(G, ψ)` indexed by its component group:
the global component group `𝒮_ψ` (a finite abelian group), its elliptic subset
`𝒮_ψ,ell`, the sign character `ε^G_ψ`, the distinguished element `s_ψ`, and for
each component `x` the linear forms `f ↦ f_G(ψ, x)` (the operator side) and
`f ↦ f'_G(ψ, x)` (the endoscopic side, the stable linear form of the endoscopic
datum attached to `(ψ, x)`) on the global test functions `H̃(G)`. -/
structure ComponentTerms where
  /-- The global component group `𝒮_ψ`. -/
  S : Type s
  [commGroup : CommGroup S]
  [fintype : Fintype S]
  [decEq : DecidableEq S]
  /-- The elliptic subset `𝒮_ψ,ell` of components that contain elliptic elements
  (equivalently, a regular Weyl element). -/
  ell : Finset S
  /-- The sign character `ε^G_ψ` of `𝒮_ψ`, with values `±1`. -/
  sign : S →* ℤˣ
  /-- The distinguished element `s_ψ` of `𝒮_ψ`. -/
  sPsi : S
  /-- The global test functions `H̃(G)`. -/
  H : Type h
  /-- The operator side `f ↦ f_G(ψ, x)`. -/
  op : S → H → ℂ
  /-- The endoscopic side `f ↦ f'_G(ψ, x)`. -/
  endo : S → H → ℂ

attribute [instance] ComponentTerms.commGroup ComponentTerms.fintype ComponentTerms.decEq

namespace ComponentTerms

variable (C : ComponentTerms.{s,h})

/-- The signed sum `∑_{x ∈ T} ε^G_ψ(x) (f'_G(ψ, s_ψ x) - f_G(ψ, x))` over a set `T`
of components, in the order of Arthur (5.2.8) and (4.5.16): endoscopic side minus
operator side. -/
def signedSum (T : Finset C.S) (f : C.H) : ℂ :=
  ∑ y ∈ T, ((C.sign y : ℤ) : ℂ) * (C.endo (C.sPsi * y) f - C.op y f)

/-- The simplifications available for a generic parameter: `s_ψ = 1` and
`ε^G_ψ = 1`. -/
def Generic : Prop :=
  C.sPsi = 1 ∧ C.sign = 1

/-- For a generic parameter the signed sum is the plain sum of differences
`f'_G(ψ, x) - f_G(ψ, x)`, in the same order. -/
theorem signedSum_of_generic {C : ComponentTerms.{s,h}} (hC : C.Generic)
    (T : Finset C.S) (f : C.H) :
    C.signedSum T f = ∑ y ∈ T, (C.endo y f - C.op y f) := by
  obtain ⟨h1, h2⟩ := hC
  unfold signedSum
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h1, h2, one_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

/-- The signed sum in the opposite order of Mok (5.7.14) and (5.7.23), operator
side minus endoscopic side, is the negative of `signedSum`. -/
theorem sum_op_sub_endo (T : Finset C.S) (f : C.H) :
    ∑ y ∈ T, ((C.sign y : ℤ) : ℂ) * (C.op y f - C.endo (C.sPsi * y) f) =
      -C.signedSum T f := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Transport of a generic signed sum along a bijection `e : X ≃ T` from an
abstract index set onto a set `T` of components: if `a` and `b` record the
operator and endoscopic terms at `e x`, then `∑_x (b x - a x)` is the signed sum
over `T`. -/
theorem sum_sub_eq_signedSum {C : ComponentTerms.{s,h}} (hC : C.Generic)
    {X : Type x} [Fintype X] (T : Finset C.S) (e : X ≃ T) (f : C.H)
    (a b : X → ℂ) (ha : ∀ i, a i = C.op (e i) f) (hb : ∀ i, b i = C.endo (e i) f) :
    ∑ i, (b i - a i) = C.signedSum T f := by
  rw [signedSum_of_generic hC, ← Finset.sum_coe_sort T]
  rw [← e.sum_comp (fun y : T => C.endo (y : C.S) f - C.op (y : C.S) f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, hb]

end ComponentTerms

end Langlands.Endoscopy.Tempered
