import Langlands.Stabilization.Descent.DescentLevels
import Langlands.Stabilization.Descent.DescentUnramified
import Langlands.Stabilization.Descent.DescentAuxiliary
import Langlands.Stabilization.Descent.DescentVanishing

/-! # The first vanishing lemma with the restricted product and auxiliary levels -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer DescentRows DescentGeneration RestrictedProduct
open scoped Classical

universe u v w

namespace FirstVanishing

variable {ι : Type u} {I : ι → Type u} [∀ i, Group (I i)]
  (K G : ∀ i, Subgroup (I i)) (V V' : Finset ι)

/-- The connected group supported at the auxiliary places. -/
def auxiliary : Subgroup (Adeles K) :=
  slice K ((V' : Set ι) \ V) ⊓ localSubgroups K G

/-- One rational class, after transport of the two characters to the reference group. -/
structure Term (ω ωH : Adeles K →* ℂˣ) {B : Tests.{v,w}} (Y : DescentTerm B)
    (U : Type u) [Group U] where
  SC : Subgroup (auxiliary K G V V')
  p : auxiliary K G V V' →* U
  s : U → auxiliary K G V V'
  section_p : Function.RightInverse s p
  identity : s 1 = 1
  kernel : p.ker = Subgroup.center (auxiliary K G V V') ⊔ SC
  central : ∀ a ∈ Subgroup.center (auxiliary K G V V'), ω a.val = ωH a.val
  cover : ∀ a ∈ SC, ω a.val = ωH a.val
  P : (V' \ V : Finset ι) → AuxiliaryPlace (auxiliary K G V V')
  laws : ∀ i, (P i).Laws
  components : ∀ a : auxiliary K G V V', ωH a.val = ∏ i, (P i).χ a
  aux : U → Matching Y.A B
  T : U → Y.A.Q →ₗ[ℂ] B.Q
  transfer : ∀ t, (aux t).IsTransfer (T t)
  regular : ∀ t, ∀ j : Y.M.regular, j.val ∈ (aux t).regular
  complete : ∀ t j, (∏ i, (P i).value (s t)) • (aux t).coeff ⟨j.val, regular t j⟩ =
    (∏ i, (P i).value 1) • Y.M.coeff j
  determines : Y.M.Determines
  ad : slice K ↑V → ∀ j : Y.M.regular, Equiv.Perm (Classes Y.M j)
  covariance : ∀ a j t, Y.M.coeff j (ad a j t).val =
    (↑(ωH a.val)⁻¹ : ℂ) * Y.M.coeff j t.val
  isotypic : ∀ a j t, Y.A.orbital (ad a j t).val Y.f = (ω a.val : ℂ) * Y.A.orbital t.val Y.f

variable {K G V V'} {ω ωH : Adeles K →* ℂˣ} {B : Tests.{v,w}} {Y : DescentTerm B}
  {U : Type u} [Group U]

/-- The weighted inner summand in VII.7.1 (3). -/
def Term.weighted (L : Term K G V V' ω ωH Y U) (t : U) : B.Q :=
  (↑(ω (L.s t).val * Y.weight) : ℂ) • L.T t (Y.A.classOf Y.f)

end FirstVanishing

open FirstVanishing

/-- VII.7.4, including the normalized value of every inner average in the
case of equal characters. The named premises are the four component calculations. -/
def DescentFirstVanishingStatement : Prop :=
  DescentGenerationStatement.{u,u} → DescentUnramifiedStatement.{u,u} →
  DescentLevelsStatement.{u,v,w} → DescentAuxiliaryStatement.{u,v,w} →
  ∀ {ι : Type u} {I : ι → Type u} [∀ i, Group (I i)]
    [∀ i, TopologicalSpace (I i)] [∀ i, IsTopologicalGroup (I i)]
    (K G : ∀ i, Subgroup (I i)) (V V' : Finset ι) (D : Subgroup (Adeles K))
    (L : ∀ i, i ∉ V → AdjointLevel (K i)) (ω ωH : Adeles K →* ℂˣ),
    V ⊆ V' → (∀ i ∉ V, IsOpen (K i : Set (I i))) →
    (∀ i ∉ V, ∀ a : I i, ∃ g ∈ G i, ∃ k ∈ K i, a = g * k) →
    (localSubgroups K G : Set (Adeles K)) ⊆ closure (approximants K G D ↑V') →
    Continuous ω → Continuous ωH → (∀ a ∈ D, ω a = ωH a) →
    (∀ i, i ∉ V → ∀ a ∈ K i, ω (mulSingle K i a) = 1) →
    (∀ i (h : i ∉ V) a, ωH (mulSingle K i a) = (L i h).χ ((L i h).p a)) →
    ∀ {C : Type u} [Fintype C] {U : C → Type u} [∀ c, Group (U c)] [∀ c, Fintype (U c)]
      {B : Tests.{v,w}} (Y : C → DescentTerm B)
      (R : ∀ c, Term K G V V' ω ωH (Y c) (U c)),
      (∀ c, (Nat.card (U c) : ℂ)⁻¹ • ∑ t, (R c).weighted t =
        if ω = ωH then (Y c).value else 0) ∧
      descentAverage (fun c => (R c).weighted) = if ω = ωH then ∑ c, (Y c).value else 0

end Langlands.Stabilization.Descent
