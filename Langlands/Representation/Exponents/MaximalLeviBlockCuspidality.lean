import Langlands.Representation.Exponents.MaximalLeviBlockInduction
import Langlands.Representation.Exponents.MaximalLeviBlockTwists

/-! # Objects of the twist block of a supercuspidal representation are supercuspidal

Let `ρ` be a representation of `M(F)` whose proper Jacquet modules vanish, and assume
Renard VI.5.2 (`LeviInductionNoSupercuspidalSubquotientStatement`). Every representation `X`
of `M(F)` whose irreducible subquotients are all unramified twists of `ρ` then has vanishing
proper Jacquet modules: each irreducible subquotient is a twist of `ρ`, hence supercuspidal,
and a representation all of whose irreducible subquotients are supercuspidal is
supercuspidal (`isSupercuspidal_of_forall_irreducible_isSubquotient`, from VI.5.2).
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance blockCuspidalityPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- Let `ρ` be a representation of the Levi `M(F)` of a represented parabolic whose proper
Jacquet modules vanish. Under Renard VI.5.2, every object of the unramified twist block of
`ρ` also has vanishing proper Jacquet modules. -/
theorem inTwistBlock_properJacquet_subsingleton
    (h52 : LeviInductionNoSupercuspidalSubquotientStatement.{u, max u v})
    (p : P ⟶ G) (l : M ⟶ P) (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hcusp : haveI := hl.isConnectedReductive.isAffineHom
      letI := leviPointTopology l hl
      haveI := leviPoints_locallyCompactSpace p l hp hl
      haveI := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
        (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
        (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
        (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
        (hmul' : IsIso (subgroupMultiplication l' r')),
        ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X →
    ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
      (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj X) := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro X hX
  have htw : ∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
      IsTwistBy (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ σ →
      IsSupercuspidal σ := by
    rintro σ ⟨ψ, T, hT⟩
    exact properJacquet_subsingleton_of_unramifiedTwist_linearEquiv ρ σ hcusp ψ T hT
  exact isSupercuspidal_of_forall_irreducible_isSubquotient h52 M hl.isConnectedReductive X
    (fun σ hσ hσX => htw σ (hX σ hσ hσX))

end Langlands.Aubert.General.RepresentedParabolic
