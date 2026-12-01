import Langlands.Global.AdelicNormOneWeakLinearCombination
import Langlands.Global.AdelicIntrinsicWeakConstantTerm
import Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries
import Langlands.Global.AdelicNestedLeviSquareIntegrableInduction
import Langlands.Global.AdelicSquareIntegrableTwistUniqueness
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof

/-! # Levi slices of the square-integrable part of a weak constant term

Let `I ≤ J` be standard indices, `M = M_J`, and `L` the intrinsic standard index of `P_I ∩ M` in
the intrinsic standard family of `M`. Let `f` be a continuous function on `G(𝔸)`, left invariant
under `G(F)`, with weak constant terms `ψ` along `P_J` and `E_I` along `P_I`, and let
`E_I = ∑_{λ ∈ s} (φ_λ)_λ + f₁` be a decomposition with square-integrable inducing forms `φ_λ` and
a remainder `f₁` satisfying the Library's orthogonality condition
(`IsSquareIntegrableOrthogonal`: integrability and vanishing of the pairing integrals of (3.7)
against all square-integrable forms at every point of the positive split component, for an
arbitrary function at chosen quotient representatives). Suppose that a normalized Levi slice
of `ψ` along `M` is a finite combination `∑_j a_j E_j` of automorphic forms on `M(𝔸)`, whose weak
constant terms along `L` have decompositions `∑_{μ ∈ t_j} (φ'_{j,μ})_μ + r_j` of the same kind.
If the slice of `f₁` is orthogonal to the square-integrable forms of `L`, then the slice of
`∑_{λ ∈ s} (φ_λ)_λ` is `∑_j a_j ∑_{μ ∈ t_j} (φ'_{j,μ})_μ`.

In the proof of Lemma 7.2 (P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426
(2023), journal p. 29), the regularized Levi pairings `r^T_{R₁}` of the restricted weak constant
terms, integrated over the split shell and `K`, are rewritten using Lemma 3.8 (iv) (journal
p. 14) and the definition (7.9) as regularized face integrals whose integrands are the extended
pairings `p_{P₁}` of the weak constant terms along the parabolics `P₁ ⊂ Q` with
`P₁ ∩ M_Q = R₁`. On journal p. 15, `A^{temp,c}_P(G)` is the subspace of tempered forms
`ψ` with `p_P(φ, ψ) = 0` for every `φ ∈ A^2_P(G)`, while `A^2_P(G)` consists of normalized forms
(split-component equivariance `φ(exp X g) = e^{ρ_P(X)} φ(g)`, journal pp. 9–10) of finite norm;
the sum `A^{temp,c}_P(G) ⊕ A^2_P(G)` is direct, and for `φ = φ₁ + φ₂` in it the extended pairing
is `p_P(φ, ψ) = p_P(φ₂, ψ)`. In (7.9) (journal p. 25) the pairing of a twist `φ_λ`, with `φ` in
that direct sum, is the regularized integral of `e^{λ(X)} p(φ, Ψ)(X)`: the extended pairing is
applied to `φ = φ₁ + φ₂` before the external twist, so only the normalized square-integrable
summand `φ₂` is retained, and the character factor `e^{λ(X)}` multiplies the pairing under the
integral; the definition extends linearly to finite sums of twists. That step therefore compares
the restriction of the retained
sum of twists of a weak constant term with the retained sum of twists of the restricted weak
constant term. This module proves that comparison for the Library's finite-twist formulation
(`IsSquareIntegrableTwistDecomposition`), which is not Delorme's p. 15 decomposition itself:
its remainder need only satisfy the orthogonality condition above. The comparison is proved
under the stated orthogonality hypothesis on the restricted remainder; the hypothesis is not
proved here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

attribute [local instance] isClosedImmersion_p

private local instance sqSliceAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance sqSliceAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance sqSliceFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

/-! ### Linearity of normalized Levi slices and of parameter twists -/

/-- A normalized relative Levi slice of a finite sum over a `Finset` is the sum of the slices. -/
theorem normalizedRelativeLeviSlice_finsetSum {Q : StandardIndex F G fam.i fam.ν}
    {K : Subgroup (AdelicGroupPoints F G)} (y : fam.relativeSimpleRoots Q → ℝ) (k : K)
    {ιs : Type*} (s : Finset ιs) (f : ιs → AdelicGroupPoints F G → ℂ) :
    fam.normalizedRelativeLeviSlice y k (∑ i ∈ s, f i) =
      ∑ i ∈ s, fam.normalizedRelativeLeviSlice y k (f i) := by
  funext m
  simp only [normalizedRelativeLeviSlice, Finset.sum_apply, Finset.mul_sum]

/-- A normalized relative Levi slice of a difference is the difference of the slices. -/
theorem normalizedRelativeLeviSlice_sub {Q : StandardIndex F G fam.i fam.ν}
    {K : Subgroup (AdelicGroupPoints F G)} (y : fam.relativeSimpleRoots Q → ℝ) (k : K)
    (f g : AdelicGroupPoints F G → ℂ) :
    fam.normalizedRelativeLeviSlice y k (f - g) =
      fam.normalizedRelativeLeviSlice y k f - fam.normalizedRelativeLeviSlice y k g := by
  funext m
  simp only [normalizedRelativeLeviSlice, Pi.sub_apply, mul_sub]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global.AdelicGroupPoints

/-- A parameter twist of a scalar multiple is the scalar multiple of the twist. -/
theorem IsIwasawaCompact.parameterTwist_smul {F : Type} [Field F] [NumberField F]
    {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact p K) (c : ℂ) (f : AdelicGroupPoints F G → ℂ)
    (lam : ComplexCharacterParameter F P) :
    hK.parameterTwist (c • f) lam = c • hK.parameterTwist f lam := by
  funext g
  simp only [IsIwasawaCompact.parameterTwist, Pi.smul_apply, smul_eq_mul]
  ring

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p

private local instance sqSliceAffineHom' (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance sqSliceAffine' (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance sqSliceFiniteType' (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "M" => fam.M J
local notation "FunM" => (AdelicGroupPoints F (fam.M J) → ℂ)
local notation "low" => fam.intrinsicStandardFamily J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "KMinf" => (K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom).comap
  (ofInfinite F M).toMonoidHom
set_option quotPrecheck false in
local notation "rhoM" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM" => fam.leviSmooth J
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)

/-- **Levi slices of the square-integrable part of a weak constant term.** Let `K` be a maximal
compact subgroup of `G(𝔸)` with Iwasawa coverage for the minimal standard parabolic, `rho` a
closed matrix embedding, `K_M = K ∩ M_J(𝔸)` maximal compact in `M_J(𝔸)` with Iwasawa coverage
for the minimal parabolic of the intrinsic family of `M_J`, `I ≤ J`, and `L` the intrinsic index
of `I` in `M_J`, with Iwasawa coverage for `P_I` by `K` and for `P^M_L` by `K_M`. Let `f` be a
continuous function on `G(𝔸)`, left invariant under `G(F)`, with weak constant terms `ψ` along
`P_J` and `E_I` along `P_I` (for the infinite part of `K`), and let `(s, φ)` decompose `E_I` into
the twists `(φ λ)_λ` of square-integrable inducing forms and a remainder satisfying
`IsSquareIntegrableOrthogonal` (the Library's finite-twist formulation). Let `E j`,
`j ∈ Iu`, be automorphic forms on `M_J(𝔸)` (for the top index of the intrinsic family, the
restricted embedding, the smooth structure of `M_J` and the infinite part of `K_M`) with weak
constant terms `ew j` along `L` and decompositions `(t j, φ' j)` of the same kind for `K_M`.

If, at the split point with coordinates `y` and at `k ∈ K`, the normalized slice of `ψ` is the
function `∑_j a j • E j` on all of `M_J(𝔸)`, and the slice of the remainder
`E_I - ∑_{λ ∈ s} (φ λ)_λ` is orthogonal to the square-integrable forms of `L`, then the slice of
`∑_{λ ∈ s} (φ λ)_λ` is `∑_j a j • ∑_{μ ∈ t j} (φ' j μ)_μ`. -/
def WeakShellSquareIntegrableSliceStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p fam.bot) K → IsClosedSubgroup rho →
  ∀ (_ : IsMaximalCompactSubgroup F M KM) (_ : IsIwasawaCompact ((low).p (low).bot) KM)
    (I : Idx) (hI : I ≤ J) (hKI : IsIwasawaCompact (fam.p I) K)
    (hKL : IsIwasawaCompact ((low).p (Lₗ(I, hI))) KM) (f : Fun), Continuous f →
    IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) f →
  ∀ (ψ EI : Fun), fam.IsWeakConstantTerm hsmooth Kinf rho J f ψ →
    fam.IsWeakConstantTerm hsmooth Kinf rho I f EI →
  ∀ (s : Finset (ComplexCharacterParameter F (fam.P I)))
    (φ : ComplexCharacterParameter F (fam.P I) → Fun),
    fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hKI EI s φ →
  ∀ {Iu : Type} [Fintype Iu] (E ew : Iu → FunM)
    (t : Iu → Finset (ComplexCharacterParameter F ((low).P (Lₗ(I, hI)))))
    (φ' : Iu → ComplexCharacterParameter F ((low).P (Lₗ(I, hI))) → FunM),
    (∀ j, (low).IsAutomorphicOn hsM KMinf rhoM (low).top (E j)) →
    (∀ j, (low).IsWeakConstantTerm hsM KMinf rhoM (Lₗ(I, hI)) (E j) (ew j)) →
    (∀ j, (low).IsSquareIntegrableTwistDecomposition rhoM hsM hcM hKL (ew j) (t j) (φ' j)) →
  ∀ (y : X) (k : K) (a : Iu → ℂ),
    fam.normalizedRelativeLeviSlice y k ψ = ∑ j, a j • E j →
    (low).IsSquareIntegrableOrthogonal KM hKL.isCompact rhoM hsM hcM (Lₗ(I, hI))
      (fam.normalizedRelativeLeviSlice y k (EI - ∑ lam ∈ s, hKI.parameterTwist (φ lam) lam)) →
    fam.normalizedRelativeLeviSlice y k (∑ lam ∈ s, hKI.parameterTwist (φ lam) lam) =
      ∑ j, a j • ∑ mu ∈ t j, hKL.parameterTwist (φ' j mu) mu

/-- The slice of the ambient square-integrable part and `∑_j a j • ∑_{μ ∈ t j} (φ' j μ)_μ` are two
square-integrable twist parts of the slice of `E_I` with orthogonal remainders, so they agree. -/
theorem weakShellSquareIntegrableSlice :
    fam.WeakShellSquareIntegrableSliceStatement J (K := K) rho hsmooth hcalc := by
  classical
  intro hMax hK hrho hMaxM hKM I hI hKI hKL f hf hInv ψ EI hψ hEI s φ hdec Iu _ E ew t φ' hE hew
    hdec' y k a hslice horth
  -- The slice of `ψ` has the weak term `∑_j a j • ew j` along `L`.
  have hsum := (low).isWeakConstantTerm_sum_smul (Lₗ(I, hI)) hsM KMinf rhoM hE hew a
  rw [← hslice] at hsum
  -- It is the slice of `E_I` (Lemma 3.8 (iv) in the form of the Library).
  obtain ⟨s', c, hC, hgQ⟩ := hψ
  have hDecStmt : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hDec : ∀ lam ∈ s', ∃ t b, fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho I
      (fam.constantTerm I (c lam)) t b := fun lam hlam =>
    hDecStmt F G fam.connectedReductive K rho hsmooth hMax hrho fam hK I _
      (constantTermAutomorphy F G fam Kinf rho hsmooth hrho J I hI (c lam)
        (hC.automorphic lam hlam))
  have hSEI : ∑ j, a j • ew j = fam.normalizedRelativeLeviSlice y k EI :=
    fam.intrinsicWeakConstantTerm_of_nested_decompositions hI hsmooth Kinf rho hsM KMinf rhoM
      hf hInv hC hgQ hEI hDec y k hsum
  -- The slice of the ambient twist sum is a twist sum along `L`.
  let pp : ComplexCharacterParameter F (fam.P I) → ℂ := fun lam =>
    parameterPower F (fam.P I) lam (fam.liftedRelativeSplitPoint hI y).val
  have hS : fam.normalizedRelativeLeviSlice y k (∑ lam ∈ s, hKI.parameterTwist (φ lam) lam) =
      ∑ lam ∈ s, hKL.parameterTwist (pp lam • fam.normalizedRelativeLeviSlice y k (φ lam))
        (fam.intrinsicNestedParameterEquiv hI lam) := by
    rw [fam.normalizedRelativeLeviSlice_finsetSum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [fam.normalizedRelativeLeviSlice_parameterTwist hI hKI hKL y k (φ lam) lam,
      IsIwasawaCompact.parameterTwist_smul]
  -- Square integrability of the inducing forms of both presentations.
  have hA2 : ∀ lam ∈ s, IsSquareIntegrableInducedForm KM hKL.isCompact rhoM hsM hcM
      ((low).p (Lₗ(I, hI))) ((low).iU (Lₗ(I, hI))) ((low).l (Lₗ(I, hI)))
      (pp lam • fam.normalizedRelativeLeviSlice y k (φ lam)) := fun lam hlam =>
    (squareIntegrableInducedForms ((low).p (Lₗ(I, hI))) ((low).l (Lₗ(I, hI))) hKL.isCompact
      rhoM hsM hcM ((low).iU (Lₗ(I, hI)))).smul_mem (pp lam)
      (fam.nestedLeviSquareIntegrableInduction hI hKI.isCompact rho hsmooth hcalc hMax hMaxM hKM
        hrho (φ lam) (hdec.1 lam hlam) y k)
  have hA2' : ∀ p ∈ Finset.univ.sigma t, IsSquareIntegrableInducedForm KM hKL.isCompact rhoM
      hsM hcM ((low).p (Lₗ(I, hI))) ((low).iU (Lₗ(I, hI))) ((low).l (Lₗ(I, hI)))
      (a p.1 • φ' p.1 p.2) := fun p hp =>
    (squareIntegrableInducedForms ((low).p (Lₗ(I, hI))) ((low).l (Lₗ(I, hI))) hKL.isCompact
      rhoM hsM hcM ((low).iU (Lₗ(I, hI)))).smul_mem (a p.1)
      ((hdec' p.1).1 p.2 (Finset.mem_sigma.mp hp).2)
  -- Orthogonality of both remainders.
  have hr₁ : (low).IsSquareIntegrableOrthogonal KM hKL.isCompact rhoM hsM hcM (Lₗ(I, hI))
      (fam.normalizedRelativeLeviSlice y k EI -
        ∑ lam ∈ s, hKL.parameterTwist (pp lam • fam.normalizedRelativeLeviSlice y k (φ lam))
          (fam.intrinsicNestedParameterEquiv hI lam)) := by
    rw [← hS, ← fam.normalizedRelativeLeviSlice_sub]
    exact horth
  have hr₂ : (low).IsSquareIntegrableOrthogonal KM hKL.isCompact rhoM hsM hcM (Lₗ(I, hI))
      (fam.normalizedRelativeLeviSlice y k EI -
        ∑ p ∈ Finset.univ.sigma t, hKL.parameterTwist (a p.1 • φ' p.1 p.2) p.2) := by
    have heq : fam.normalizedRelativeLeviSlice y k EI -
        ∑ p ∈ Finset.univ.sigma t, hKL.parameterTwist (a p.1 • φ' p.1 p.2) p.2 =
        ∑ j, a j • (ew j - ∑ mu ∈ t j, hKL.parameterTwist (φ' j mu) mu) := by
      rw [← hSEI, Finset.sum_sigma, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun mu _ => ?_
      exact IsIwasawaCompact.parameterTwist_smul hKL (a j) (φ' j mu) mu
    rw [heq]
    exact Submodule.sum_mem ((low).squareIntegrableOrthogonalSubmodule (Lₗ(I, hI)) hKL.isCompact
      rhoM hsM hcM) fun j _ => Submodule.smul_mem _ _ (hdec' j).2
  -- Uniqueness of the square-integrable twist part.
  have hEq := (low).squareIntegrableTwistPart_eq rhoM hsM hcM hKL s (Finset.univ.sigma t)
    (fun lam => fam.intrinsicNestedParameterEquiv hI lam) (fun p => p.2)
    (fun lam => pp lam • fam.normalizedRelativeLeviSlice y k (φ lam))
    (fun p => a p.1 • φ' p.1 p.2) (fam.normalizedRelativeLeviSlice y k EI) hA2 hA2' hr₁ hr₂
  rw [hS]
  refine hEq.trans ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  exact IsIwasawaCompact.parameterTwist_smul hKL (a j) (φ' j mu) mu

end Langlands.Global.StandardParabolicFamily
