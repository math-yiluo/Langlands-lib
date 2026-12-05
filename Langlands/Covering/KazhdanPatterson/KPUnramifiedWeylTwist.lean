import Langlands.Covering.KazhdanPatterson.KPUnramifiedTwist
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Group.GL.UpperBruhatCells

/-! # Unramified twists and Weyl pullbacks of genuine inducing data -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Conductor.UnramifiedPrincipalSeries (ord)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation `x ↦ g⁻¹ x g` by a lift of the permutation matrix of `w` permutes the
    diagonal coordinates: the new `i`-th coordinate is the old `w i`-th one. -/
private theorem kpTorusCoordinates_torusPermutationConj {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w) (x : leviPreimage (BlockShape.singletons r) σ) :
    kpTorusCoordinates σ (torusPermutationConj σ hg x) = fun i => kpTorusCoordinates σ x (w i) := by
  have h : diagonalUnits (kpTorusCoordinates σ (torusPermutationConj σ hg x)) =
      diagonalUnits (fun i => kpTorusCoordinates σ x (w i)) := by
    rw [diagonalUnits_kpTorusCoordinates, torusPermutationConj_apply_coe, map_mul, map_mul, map_inv,
      hg, ← diagonalUnits_kpTorusCoordinates σ x, GeneralLinear.permutation_inv,
      GeneralLinear.permutation_mul_diagonalUnits, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      mul_one]
    simp only [inv_inv]
  funext i
  apply Units.ext
  have he := congrArg (fun A : GeneralLinear r F => (A : Matrix (Fin r) (Fin r) F) i i) h
  simpa [GeneralLinear.Iwasawa.diagonalUnits_val] using he

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character composed with the Weyl conjugation is the unramified torus
    character of the permuted parameters `i ↦ z (w⁻¹ i)`. -/
private theorem kpUnramifiedTorusCharacter_torusPermutationConj (z : Fin r → ℂˣ)
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w) (x : leviPreimage (BlockShape.singletons r) σ) :
    kpUnramifiedTorusCharacter hϖ σ z (torusPermutationConj σ hg x) =
      kpUnramifiedTorusCharacter hϖ σ (fun i => z (w.symm i)) x := by
  simp only [kpUnramifiedTorusCharacter, MonoidHom.comp_apply, kpUnramifiedDiagonalCharacter_apply,
    kpTorusCoordinates_torusPermutationConj]
  rw [← Equiv.prod_comp w (fun j => z (w.symm j) ^ ord hϖ (kpTorusCoordinates σ x j))]
  simp only [Equiv.symm_apply_apply]

private theorem ext_of_character {P Q : KPPrincipalSeriesCharacter σ D ε}
    (hS : P.subgroup = Q.subgroup)
    (hω : ∀ x : P.subgroup, P.character x = Q.character ⟨x.val, hS ▸ x.property⟩) : P = Q := by
  cases P
  cases Q
  cases hS
  have h := MonoidHom.ext hω
  cases h
  rfl

/-- The Weyl pullback of an unramified twist is the unramified twist of the Weyl pullback by
    the permuted parameters `i ↦ z (w⁻¹ i)`. -/
theorem KPPrincipalSeriesCharacter.unramifiedTwist_weylTwist (P : KPPrincipalSeriesCharacter σ D ε)
    (z : Fin r → ℂˣ) {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg =
      KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (P.weylTwist hg)
        (fun i => z (w.symm i)) := by
  refine ext_of_character rfl ?_
  intro x
  exact congrArg₂ (· * ·) rfl (kpUnramifiedTorusCharacter_torusPermutationConj hϖ z hg x.val)

end Langlands.KazhdanPatterson
