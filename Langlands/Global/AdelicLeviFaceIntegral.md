# Relative face integrals from lower regularized cone integrals

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the integrated Levi model of a proper
standard parabolic \(Q\) as
\[
J_Q(T,\lambda)^Z=\int_{\mathfrak a_Q^{G,++}(T+S,T)\times K}
  \sum_{R_1\in\mathcal P_{st}(M_Q)} r^{T}_{R_1}(\dots)\,dX\,dk
\]
and then, using Lemma 3.8 (iv) (journal p. 14) and the definition (7.9) (journal p. 25) for
\(M_Q\) and \(R_1\), as a sum over the standard parabolics \(P_1\subseteq Q\) of regularized
integrals of the exponential polynomials \(p_{P_1}\) over the regions
\(\mathfrak a_Q^{G,++}(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\) (journal p. 29). The second
step integrates, over the split shell of \(Q\), the regularized integral of \(M_Q\) along the
negative Levi cone of \(R_1=P_1\cap M_Q\), and recognizes the result as one regularized integral
over the sum region.

This module proves that step for one pair \(P_I\subseteq P_Q\) and arbitrary exponential-polynomial
data (`LeviFaceIntegralStatement`, proved by `leviFaceIntegral`): if lower data on the Levi of
\(Q\) agree, at every split point, with ambient data on \(I\) at the nested split points, then the
lower regularized cone integrals are integrable over the split shell of \(Q\) and their integral
is the relative face integral of the ambient data. The data are hypotheses; the module does not
construct them from Eisenstein series or test functions, and it contains neither the integration
over \(K\) nor Lemma 3.8 (iv).

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics indexed by the standard indices (sets of
simple relative roots). `I ≤ Q` are standard indices (`hIQ`), with parabolics
\(P_I\subseteq P_Q\) and Levi factor \(M_Q\) of \(P_Q\).

- `fam.intrinsicStandardFamily Q` is the standard parabolic family of \(M_Q\) for the same maximal
  split torus and cocharacter (module `Langlands.Global.AdelicIntrinsicStandardFamily`); its
  simple roots are those in `Q`. `fam.intrinsicStandardIndex Q I hIQ` is the standard index of
  this family given by the same set `I`; write `L` for it. Its relative simple roots are the
  simple roots in `Q` outside `I`.
- For a standard index `J` of a family, `UnitaryPairingExpansion J` is a finite set of unitary
  exponents \(\lambda\) with polynomial coefficients \(P_\lambda\) in coordinates indexed by the
  simple roots outside `J`; `eval` gives the function
  \(c\mapsto\sum_\lambda e^{\sum_\alpha c_\alpha\langle\lambda,\check\alpha_J\rangle}P_\lambda(c)\),
  and `IsRegular` says that every value \(\langle\lambda,\check\alpha_J\rangle\) of a listed
  exponent is nonzero (module `Langlands.Global.AdelicTruncatedEisensteinPairing`).
  `regularizedConeIntegral Tp` is the regularized integral of the data over the negative coroot
  cone translated to the projection of `Tp` (Delorme's \(r^{T}_J\) of (7.9), up to the constant
  \(C_J\) of (7.8), journal pp. 24–25).
- For `y : fam.relativeSimpleRoots Q → ℝ` (one coordinate for each simple root outside `Q`) and
  `c` (one coordinate for each simple root in `Q` outside `I`),
  `fam.nestedRelativeSplitAdd hIQ (y, c)` is the coordinate vector, at the level `I`, of the sum
  of the split vector of `y` for `Q` in `G` and the split vector of `c` for `L` in \(M_Q\)
  (module `Langlands.Global.AdelicNestedSplitHaarCoordinates`).
- `fam.characteristicCorootSplitShell Q Tp S` is the split shell of `Q` between the cutoffs `Tp`
  and `Tp + S` in the coordinates `y` (module
  `Langlands.Global.AdelicCharacteristicCorootShellIntegral`); it carries Lebesgue measure.
- For ambient data `d` on `I`, `d.relativeFaceIntegral hIQ Tp S` (module
  `Langlands.Global.AdelicRegularizedPairingIncrement`) is a sum over the exponents of `d` of
  integrals over the strict split shell of `Q` between `Tp` and `Tp + S`, written in the
  coordinates of the simple roots outside `Q` with Lebesgue measure. The integrand at a split
  point is the regularized integral of the exponential polynomial of `d` along the translated
  negative face spanned by the coordinates of the simple roots in `Q` outside `I`; the vertex of
  the face has the coordinates at the level `I` of \(\pi_I T_p + H - \pi_Q T_p\), where \(H\) is
  the split vector of the point and \(\pi_I\), \(\pi_Q\) are the projections onto
  \(\mathfrak a_{P_I}\) and \(\mathfrak a_{P_Q}\) along the coroots of `I` and `Q`
  (`levelProjection`). This is Delorme's term of \(P_1=P_I\) in the expression of \(J_Q\) on
  journal p. 29, over the split region plus the translated negative Levi cone.

## The statement

`LeviFaceIntegralStatement fam hIQ` says: for

- ambient data `d : fam.UnitaryPairingExpansion I` with `d.IsRegular`,
- a family `E : (fam.relativeSimpleRoots Q → ℝ) → (fam.intrinsicStandardFamily Q).UnitaryPairingExpansion L`
  with `(E y).IsRegular` for every `y`,
- the compatibility `(E y).eval c = d.eval (fam.nestedRelativeSplitAdd hIQ (y, c))` for all `y`
  and `c`,
- and cutoffs `Tp S : V fam.T` with `Tp` in the real coroot span,

the function \(y\mapsto\) `(E y).regularizedConeIntegral Tp` is integrable on
`fam.characteristicCorootSplitShell Q Tp S`, and
\[
\int_{\text{split shell of }Q}(E_y)\text{.regularizedConeIntegral}(T_p)\,dy
  = d\text{.relativeFaceIntegral}(T_p,S).
\]
The lower regularized cone integral is taken in the intrinsic family of \(M_Q\), whose
weights at the level `L` evaluate `Tp` through its coroot part along \(M_Q\).

In Delorme's argument, `d` plays the role of the exponential polynomial \(p_{P_1}\) of the weak
constant terms along \(P_1=P_I\), and `E y` that of the exponential polynomial of the pairing
along \(R_1=P_1\cap M_Q\) of the normalized Levi restrictions, with the central translate by the
split vector of `y` acting on the whole pairing. The compatibility hypothesis is the
identification of the latter with \(p_{P_1}\) at the nested split points, which Delorme obtains
from Lemma 3.8 (iv); this module assumes it. The statement has no central variable \(Z\) and no integration
over \(K\).

## Proof

The implemented proof has two parts.

**Pointwise identity.** Fix a split point `y`. The intrinsic weights of `Tp` at the level `L` are
the ambient fundamental weights of \(T_p-\pi_Q T_p\) (`intrinsicWeightCoordinate_eq`): both are
computed through the common torus, using that the projections along the coroots of `Q` agree in
the two families (`nestedProjectedCoroots`), that weights vanish on the root annihilator, and the
values of both families of weights on the shared coroots. The projected simple coroots of
\(M_Q\) at the level `L` are the ambient projected simple coroots at the level `I`, so the
coordinates at the level `I` of a lower split vector are its Levi coordinates on the roots in `Q`
and zero outside `Q`. Hence the nested point `nestedRelativeSplitAdd (y, c + w_L(Tp))` has, at a
root \(\alpha\) outside `I`, the coordinate of the face vertex plus \(c_\alpha\) when \(\alpha\in Q\)
(`nested_vertex`). Writing every regularized orthant term with vertex `b` as the term with
vertex `0` of the shifted polynomial times \(e^{\langle b,z\rangle}\), and reindexing the face
coordinates by the Levi simple roots, both the lower cone integral of `E y` and the sum over the
exponents of `d` of the face integrands at `y` become sums of regularized orthant terms with
vertex `0` in the Levi coordinates. Their exponential polynomials agree at every real point by
the compatibility hypothesis, so the two sums are equal by presentation independence of the
regularized integral (`sum_regularizedOrthantTerm_eq_of_eval_eq`, which uses unitarity and
regularity of both presentations).

**Integration.** Each face integrand is continuous in `y`: the vertex is affine in `y`, and the
regularized integral of the translated face polynomial is a polynomial in the vertex. The split
shell agrees almost everywhere with a compact closed cell (`relativeSplitBaseChart`, using
`Tp` in the coroot span), so each integrand is integrable on the shell, and so is the lower cone
integral, a finite sum of them. The relative face integral is a sum over the exponents of
integrals over the strict split base in the complementary face coordinates; the measure-preserving
relabelling of these coordinates by the simple roots outside `Q`
(`volume_measurePreserving_piCongrLeft`) carries the base onto the split shell and the integrand
onto the face integrand. Exchanging the finite sum with the integral gives the identity.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Lemma 3.8 (journal p. 14); (7.8) (journal p. 24); (7.9) (journal p. 25); Lemma 7.2
(journal p. 26); the expressions of \(J_Q(T,\lambda)^Z\) (journal p. 29).
