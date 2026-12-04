# Generic affine labels for one relative Eisenstein series

Module `Langlands.Global.AdelicRelativeEisensteinGenericAffineLabelsStatement`, namespace
`Langlands.Global`. It defines the predicate `HasRelativeEisensteinGenericAffineLabels` and states
the proposition `RelativeEisensteinGenericAffineLabelsStatement`. It proves nothing. The proposition
records the constant-term and coweight properties of one relative Eisenstein series that the
definedness step of Lapid's Proposition 5 uses.

## The predicate

Let \(P_I\subseteq Q\) be standard, with \(Q\) given by the finite set `SQ` of simple roots. Fix
a real linear chart \(e:\mathbb R^n\simeq X^*(P_I)\otimes\mathbb R\) and, for each standard
\(R\), a finite affine list \(a_R\) (`AffineExponentLabels I R`) of maps
\(\lambda\mapsto A_j\lambda+c_j\) from parameters of \(P_I\) to parameters of \(P_R\).
`HasRelativeEisensteinGenericAffineLabels … SQ I E e a` asks, for every \(R\le Q\):

- there is an open dense \(U\subseteq\mathbb R^n\) such that, for each \(x\in U\) and
  \(\lambda=i\,e(x)\), the constant term of \(E(\lambda)\) along \(R\) is a finite sum
  \(\sum_j v_j\), where \(v_j\) has a polynomial orbit (`HasPolynomialOrbit`) with the
  unnormalized label \(A_j\lambda+c_j\) and a degree bound \(m\). Here \(m\) may depend on
  \(x\), and \(U\) may depend on \(R\);
- `HasRelativeAffineEdgeSigns` for \(a_R\). For every \(\alpha\in\Delta_0^Q\setminus\Delta_0^R\)
  and every \(H\) annihilating the simple roots of \(R\), with zero level projection to
  \(\mathfrak a_Q\) and \(\beta(H)=\delta_{\alpha\beta}\) for the other simple roots \(\beta\) of
  \(Q\) (the relative fundamental coweight of \(\alpha\)), each label satisfies
  \(x_j=\operatorname{Re}\langle c_j-\rho_R,H\rangle\le 0\). If \(x_j=0\), there is a real
  parameter \(t\) of \(P_I\) whose restriction to the maximal split torus lies in
  `relativeRootSpanReal` (zero central component) with \(\langle A_j(it),H\rangle\ne0\).

## Hypotheses of the proposition

- a number field `F`; an affine group scheme `G` over `F`, locally of finite type, connected
  reductive (`hG`); a maximal split torus `i : T → G` (`hi`, `i` a monomorphism), a generic
  cocharacter `ν` (`hν`) and the standard family `StandardParabolicFamily.ofMaximalSplitTorus`;
  relative root reflection data `D`; bijectivity `hρ` of `restrictToTorus F i ν ∅`;
- a subgroup `K` of `G(𝔸)` that is maximal compact, gives the Iwasawa decomposition for the
  minimal standard parabolic (`hK₀`) and for every standard parabolic (`hK`), and satisfies
  `AdelicSiegelFactors.IsPositiveTorusCompatible` for every Siegel torus setup;
- a matrix representation `rho : G → GL_N` that is a closed immersion (`IsClosedSubgroup rho`)
  with `0 < N`; `hsmooth`, smoothness of `G` of relative dimension `d`; and a commutator
  datum `hcalc : AdelicDifferentialCommutator F G hsmooth`;
- standard indices `S ⊆ SQ`, giving `P_I ⊆ Q`, and a form `ψ` with
  `IsSquareIntegrableInducedForm` for `P_I`;
- a nested Levi presentation `t` of `P_I` inside `Q`, a function
  `E : X^*(P_I) ⊗ ℂ → (G(𝔸) → ℂ)` and a set `DE` of complex parameters such that
  - in every real linear chart, the set of real points whose imaginary parameter lies in `DE`
    is open and dense;
  - for every `g`, `λ ↦ E(λ)(g)` satisfies `IsMeromorphicInCoordinatesOn` with domain `DE`:
    in every complex linear chart it is meromorphic on the whole parameter space, and `DE` is
    an open dense set on which it is holomorphic;
  - there is `B` such that, at every parameter whose intrinsic image is `B`-regular in the
    chamber of `M_Q`, the relative series of the parameter twist of `ψ` is absolutely summable
    and equals `E(λ)`;
  - at every imaginary parameter in `DE`, `E` is automorphic on `Q`
    (`StandardParabolicFamily.IsAutomorphicOn` with `hsmooth`, the archimedean part of `K`,
    and `rho`).

## Conclusion

For every real linear chart `e`, there are affine lists `a_R` such that
`HasRelativeEisensteinGenericAffineLabels hG hi hν D SQ.1 I E e a`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), §6, printed pp. 321–323
(`lapid-2011-asymptotic-inner-product-truncated-eisenstein`). Proposition 4 and formulas
(12)–(13) give the constant terms in the regular chamber as sums over Bruhat representatives
\(w\), with exponents \([w(\lambda+\kappa)]_R\). The Weyl transform of the inducing parameter
gives the slope \(A_j\). The transported inducing exponent \(w\kappa\) and the modulus
normalization give the offset \(c_j\). Lemma 6 (p. 322) gives
\(\operatorname{Re}\langle w\kappa,\varpi^\vee\rangle\le0\), with equality exactly when the
coweight lies in \(w\mathfrak a_P\).

Provenance: derived. On the Levi of \(Q\), the equality case is recorded as variation of the
slope along an imaginary parameter of zero central component. The expansions are required only on
an open dense set of imaginary parameters, which suffices for the use of these exponents in the
proof of Proposition 5 (p. 323).
