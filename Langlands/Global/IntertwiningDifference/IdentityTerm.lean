import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.IntertwiningDifference.RationalLevi

/-! # Left invariance of the intertwining integral under the rational points of the target -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
  {K : Subgroup (AdelicGroupPoints F G)}

/-- Let `(w, c)` be a Weyl conjugation from `(P, M)` to `(Q, M')`, with `l : M → P` a rational
Levi subgroup, `iU` and `iV` geometric unipotent radicals of `P` and `Q`, the multiplication
`M' × V → Q` an isomorphism, and `K` with Iwasawa coverage for `P`. If `φ` is left invariant under
`U(𝔸)M(F)`, the intertwining integral `g ↦ ∫ φ_λ(w⁻¹ v g) dv` is left invariant under
`rationalImage F q`. -/
theorem IsIwasawaCompact.intertwiningIntegral_rational_mul (hK : IsIwasawaCompact p K)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hW : IsWeylConjugation p l q l' w c)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (lam : ComplexCharacterParameter F P) {γ₀ : AdelicGroupPoints F G}
    (hγ₀ : γ₀ ∈ rationalImage F q) (g : AdelicGroupPoints F G) :
    hK.intertwiningIntegral iU (iV ≫ q) w φ lam (γ₀ * g) =
      hK.intertwiningIntegral iU (iV ≫ q) w φ lam g := by
  obtain ⟨m, ⟨m₀, rfl⟩, v, ⟨n, rfl⟩, rfl⟩ :=
    exists_rationalImage_levi_mul_radical l' iV hmulQ hγ₀
  have hφU : IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ :=
    fun x hx g => hφ x (Subgroup.mem_sup_left hx) g
  change hK.intertwiningIntegral iU (iV ≫ q) w φ lam
    (map F M' G (l' ≫ q) (rational F M' m₀) * map F V G (iV ≫ q) (rational F V n) * g) = _
  rw [mul_assoc, hK.intertwiningIntegral_levi_rational_mul hW hU hl hV hφ lam m₀]
  exact hK.intertwiningIntegral_radical_mul iU (iV ≫ q) w hV.1.smooth hV.1.connectedSpace
    hV.1.isUnipotent hU.1.isUnipotent hφU lam
    ⟨map F V G (iV ≫ q) (rational F V n), ⟨rational F V n, rfl⟩⟩ g

end Langlands.Global.AdelicGroupPoints
