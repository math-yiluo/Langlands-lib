import Langlands.Endoscopy.Weighted.DiagonalTangent
import Langlands.Endoscopy.Weighted.DiagonalTransversality
import Langlands.Endoscopy.Weighted.DiagonalGenericPoint

/-! # Simple vanishing over the field of definition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 10000

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool)

/-- An element with order at most one at every closed point of the chart
away from its marked fibre. -/
def SimpleAway (a : P.rationalPatch s) : Prop :=
  ∀ (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal], P.parameter s ∉ Q → a ∉ Q ^ 2

private theorem residue_point (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (Q : Ideal A) [Q.IsMaximal] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L) (g : A →ₐ[k] L),
      ∀ a, g a = 0 ↔ a ∈ Q := by
  let H := A ⧸ Q
  let _ : Field H := Ideal.Quotient.field Q
  let L := AlgebraicClosure H
  let g : A →ₐ[k] L := (IsScalarTower.toAlgHom k H L).comp (Ideal.Quotient.mkₐ k Q)
  refine ⟨L, inferInstance, inferInstance, inferInstance, g, ?_⟩
  intro a
  change algebraMap H L (Ideal.Quotient.mk Q a) = 0 ↔ _
  rw [map_eq_zero_iff _ (algebraMap H L).injective, Ideal.Quotient.eq_zero_iff_mem]

private theorem split_point (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (φ : P.Patch s →ₐ[K] L),
      ∀ a : P.rationalPatch s, φ a.val = 0 ↔ a ∈ Q := by
  obtain ⟨L, _, _, _, g, hg⟩ := residue_point k Q
  let j : K →ₐ[k] L := IsAlgClosed.lift
  let _ := j.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let φ := ((AlgHom.liftEquiv k K _ L) g).comp (P.splitEquiv s).symm.toAlgHom
  refine ⟨L, inferInstance, inferInstance, φ, ?_⟩
  intro a
  simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitEquiv_symm_fixed,
    AlgHom.liftEquiv_tmul, one_smul]
  exact hg a

theorem simpleAway_of_representative (a : P.rationalPatch s)
    (p : MvPolynomial (Option Gal(K/k)) K) (he : Ideal.Quotient.mk ((P.chart s).relations n) p = a.val)
    (hs : DiagonalChart.Simple.{u,u,u} (P.chart s) n p) : P.SimpleAway s a := by
  intro Q _ ht ha
  obtain ⟨L, _, _, φ, hφ⟩ := P.split_point s Q
  apply (P.chart s).notMem_sq_of_simple n hs φ (mt (hφ (P.parameter s)).mp ht)
  rw [he]
  let i := (P.rationalPatch s).val
  have hi : Q.map i ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun b hb => (hφ b).mpr hb
  have hm := Ideal.mem_map_of_mem i ha
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left' hi 2) hm

variable {P} {τ : Type*} {x : τ → P.Pair} {f : MvPolynomial τ k}

/-- The polynomial of the section tuple already has simple zeros on the
first rational chart away from the distinguished fibre. -/
theorem SimpleSections.simpleAway (hs : SimpleSections.{u,u} P x f) :
    P.SimpleAway true (aeval (fun i => P.sectionComponent true (x i)) f) := by
  obtain ⟨F, hF, h⟩ := hs
  apply P.simpleAway_of_representative true _ _ _ h
  let q := Ideal.Quotient.mkₐ k ((P.chart true).relations n)
  let i := (P.rationalPatch true).val
  change q (aeval F f) = i (aeval (fun j => P.sectionComponent true (x j)) f)
  rw [comp_aeval_apply, comp_aeval_apply]
  exact congrArg (fun y => aeval y f) (funext hF)

end Langlands.Endoscopy.Weighted.DiagonalPencil
