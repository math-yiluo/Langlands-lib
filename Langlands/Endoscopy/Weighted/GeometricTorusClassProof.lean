import Langlands.Endoscopy.Weighted.GeometricTorusClass
import Langlands.Endoscopy.Weighted.ArithmeticTorusAssembly

/-! # Inversion of the torus class for geometric Frobenius -/

namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel LocalGalois.Separable LocalDuality StableOrbit TwistedConjugacy
open Ngo.Counting GroupTheory Representation Multiplicative

universe u v w r

/-- Changing the inertia trivialization by the value at `g⁻¹` makes the value
at `g` exactly its inverse, before applying any component map. -/
private theorem inverse_frobenius_value {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Subgroup Γ} [hI : I.Normal] {g : Γ} {A : Type v} [CommGroup A]
    [MulDistribMulAction Γ A] {R : Type w} [CommGroup R] {j : fixedGroup I A →* R}
    {P : Type r} [CommGroup P] {s : P ≃* P} {φ : R →* P}
    {e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s)}
    (he : IsFrobeniusComparison I g j s φ e) (z : Cocycle Γ A)
    (hz : IsLocallyConstant z.val) (b : A) (hb : ∀ i : I, z.val i.val = b * (i.val • b)⁻¹) :
    ∃ a : fixedGroup I A, a.val = b⁻¹ * z.val g⁻¹ * (g⁻¹ • b) ∧
      (e (lcClass z hz)).val = (twistClass s (φ (j a)))⁻¹ := by
  let t : Cocycle Γ A := ⟨fun k => b⁻¹ * z.val k * (k • b), fun k l => by
    dsimp only
    rw [z.property, mul_smul, smul_mul', smul_mul', smul_inv']
    group⟩
  have hi (i : I) : t.val i.val = 1 := by
    change b⁻¹ * z.val i.val * (i.val • b) = 1
    rw [hb i]
    group
  have hfix (k : Γ) : t.val k ∈ fixedGroup I A := by
    intro i
    have h := t.property k (k⁻¹ * i.val * k)
    rw [show k * (k⁻¹ * i.val * k) = i.val * k by group, t.property, hi i,
      hi ⟨_, hI.conj_mem' i.val i.property k⟩, smul_one, mul_one, one_mul] at h
    exact h
  let a : fixedGroup I A := ⟨t.val g⁻¹, hfix g⁻¹⟩
  have hba (i : I) : z.val i.val = b * a.val * (i.val • (b * a.val))⁻¹ := by
    rw [hb i, smul_mul', show i.val • a.val = a.val from a.property i]
    group
  have hga : (a⁻¹).val = (b * a.val)⁻¹ * z.val g * (g • (b * a.val)) := by
    have h : t.val g * (g • a.val) = 1 := by
      change t.val g * (g • t.val g⁻¹) = 1
      rw [← t.property, mul_inv_cancel]
      exact hi 1
    calc
      (a⁻¹).val = a.val⁻¹ * (t.val g * (g • a.val)) := by rw [h, mul_one, Subgroup.coe_inv]
      _ = _ := by
        change a.val⁻¹ * (b⁻¹ * z.val g * (g • b) * (g • a.val)) = _
        rw [smul_mul' g b a.val]
        group
  refine ⟨a, rfl, ?_⟩
  rw [he z hz (b * a.val) hba a⁻¹ hga, map_inv, map_inv, map_inv]

set_option maxHeartbeats 900000 in
/-- Compare geometric twists with cup-normalized classes via arithmetic Frobenius. -/
theorem geometricTorusClass : GeometricTorusClassStatement.{u,v,w} := by
  intro F _ _ _ _ T hT g hg K I A Y R _ P _ j s φ q hq e he c hc ct hct d hd y
  have hg' : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) g⁻¹ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F] := by
    rw [map_inv, hg, Galois.FiniteField.geometricFrobenius, inv_inv]
  obtain ⟨hI, hval⟩ := ArithmeticComparison.arithmeticTorusClass F T hT g⁻¹ hg'
  obtain ⟨z, hz, hy⟩ := y.property
  have hy' : y = lcClass z hz := Subtype.ext hy.symm
  subst y
  obtain ⟨b, hb⟩ := hI z hz
  obtain ⟨a, ha, heval⟩ := inverse_frobenius_value he z hz b hb
  obtain ⟨⟨a₀, x, hx⟩, hclass⟩ := hval z hz b hb
  have hfull := hc _ x (hq a a₀ (hx.1.trans ha.symm) x hx.2)
  have hproj := hclass a₀ x hx d hd
  have hinv : ct (e (lcClass z hz)) = (d (lcClass z hz))⁻¹ := by
    have h := hct (e (lcClass z hz))
    rw [heval, map_inv, hfull, hproj] at h
    exact congrArg ofAdd (Subtype.ext (congrArg toAdd h))
  refine ⟨hinv, fun κ => ?_⟩
  rw [hinv, map_inv, map_inv, MonoidHom.inv_apply]

end Langlands.Endoscopy.Weighted
