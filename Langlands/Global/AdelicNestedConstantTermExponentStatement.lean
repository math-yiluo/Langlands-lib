import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicExponentPolynomials
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.AdelicNestedExponentRestriction

/-! # Exponents of nested constant terms

Let `R ⊆ R' ⊆ Q` be standard parabolic subgroups and `φ` an automorphic form on
`Q(F) U_Q(𝔸) \ G(𝔸)`. The constant term `φ_R` is the constant term along `R` of `φ_{R'}`, and the
split component `A_{R'}` is contained in `A_R`. Two facts compare the exponents of `φ_R` and
`φ_{R'}`; they are the bookkeeping that identifies the exponents of a truncated Levi pairing
(Lapid 2011, formula (11), p.321; Arthur 1981, Lemma 2.2, p.15) with the restrictions of the
exponents of constant terms.

* `NestedConstantTermExponentStatement`: in a decomposition of `φ_R` into generalized
  eigenfunctions of `A_R` with distinct exponents, the restriction to `A_{R'}` of the exponent of
  each nonzero summand is an exponent of any given decomposition of `φ_{R'}`. It follows from
  `φ_R = (φ_{R'})_R` and the uniqueness of decompositions into generalized eigenfunctions of the
  split component (Moeglin–Waldspurger 1995, I.3.1–I.3.2, pp. 40–42).
* `NestedExponentPairingStatement`: for the canonical family, pairing a parameter `z` of `R` with
  `(Y_{R'})_R` is pairing its restriction to `A_{R'}` with `Y_{R'}`; and restriction commutes with
  complex conjugation of parameters. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

/-- **Exponents of nested constant terms.** Let `fam` be a standard parabolic family,
`R ≤ R' ≤ Q` standard indices and `φ` an automorphic function on `Q(F) U_Q(𝔸) \ G(𝔸)`. Suppose
`φ_R = ∑_{κ ∈ s} c_κ` with `c_κ` of polynomial orbit along `A_R` with unnormalized exponent `κ`
(distinct exponents, indexed by the finite set `s`), and `φ_{R'} = ∑_j f_j` with `f_j` of
polynomial orbit along `A_{R'}` with unnormalized exponent `μ_j`. Then for every `κ ∈ s` with
`c_κ ≠ 0` the restriction of `κ` to `A_{R'}` (`nestedExponentRestrict`) is one of the `μ_j`. -/
def NestedConstantTermExponentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) {N d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
    (Q R R' : StandardIndex F G fam.i fam.ν) (hRR' : R ≤ R'), R' ≤ Q →
  ∀ φ : AdelicGroupPoints F G → ℂ, fam.IsAutomorphicOn hsmooth Kinf rho Q φ →
  ∀ (n : ℕ) (s : Finset (ComplexCharacterParameter F (fam.P R)))
    (c : ComplexCharacterParameter F (fam.P R) → AdelicGroupPoints F G → ℂ),
    (∀ κ ∈ s, fam.HasPolynomialOrbit R κ n (c κ)) →
    fam.constantTerm R φ = ∑ κ ∈ s, c κ →
  ∀ (n' k : ℕ) (ex : Fin k → ComplexCharacterParameter F (fam.P R'))
    (f : Fin k → AdelicGroupPoints F G → ℂ),
    (∀ j, fam.HasPolynomialOrbit R' (ex j) n' (f j)) →
    fam.constantTerm R' φ = ∑ j, f j →
  ∀ κ ∈ s, c κ ≠ 0 → ∃ j, fam.nestedExponentRestrict hRR' κ = ex j

/-- **Restriction of parameters and the projection to `𝔞_{R'}`.** For the canonical family
`𝓕 = ofMaximalSplitTorus` and standard indices `S ≤ S'` (parabolic subgroups `R ⊆ R'`), every
complex parameter `z` of `R` satisfies, as real-linear forms on `𝔞_0 = V T`,
`Y ↦ ⟨z, (Y_{R'})_R⟩ = Y ↦ ⟨z|_{A_{R'}}, Y_{R'}⟩`, where `Y_{R'}` is the projection
`ArthurRelative.levelProjection … S'` of `Y` to `𝔞_{R'}` along `𝔞_0^{R'}`, `(·)_R` and `(·)_{R'}` are
`toCharacterDual`, and `z|_{A_{R'}} = nestedExponentRestrict`; moreover restriction commutes with
complex conjugation of parameters (`parameterConj`). -/
def NestedExponentPairingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (D : RelativeRootReflectionData i) (S S' : StandardIndex F G i ν) (h : S ≤ S')
    (z : ComplexCharacterParameter F (𝓕.P S)),
    (complexParameterPairing F (𝓕.P S) z).comp
        ((toCharacterDual F i ν S.1).comp (ArthurRelative.levelProjection hG hi ν D S'.1)) =
      (complexParameterPairing F (𝓕.P S') (𝓕.nestedExponentRestrict h z)).comp
        (toCharacterDual F i ν S'.1) ∧
    𝓕.nestedExponentRestrict h (parameterConj F (𝓕.P S) z) =
      parameterConj F (𝓕.P S') (𝓕.nestedExponentRestrict h z)

end Langlands.Global
