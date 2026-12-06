# Admissibility of Harris automorphic forms at a fixed level and infinitesimal character

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissible`.

The module states one proposition,
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.HarrisAutomorphicLevelAdmissibleStatement D C`,
about the Harris similitude group \(GG\) of central simple unitary data `D` with Harris
signature charts `C` (general `Φ`, with `E F A : Type`). The file states it and does not prove
it.

## Vocabulary

The notation is that of `Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`:
`D.automorphicForms C` is the space \(\mathcal A\) of automorphic forms on \(GG(\mathbb A)\),
with right translation `automorphicKAction` by \(K_\infty=\)`D.archimedeanCentralizer C`
(the centralizer of the Harris homomorphism \(h\), which contains the positive real scalars),
right translation `automorphicFiniteAction` by \(GG(\mathbb A_f)\), and the action
`automorphicLie` of \(\mathfrak g_{\mathbb C}=\)`D.complexLieAlgebra`;
`D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀` is the subspace
\(\mathcal A_{\chi_0}\) of forms on which the positive real scalars act by \(\chi_0\).

`Langlands.Automorphic.PlaceComponent.IsAdmissible κ W` says that for every \(d\) and every
continuous homomorphism \(\tau : K_\infty \to M_d(\mathbb C)\), the space
`PlaceComponent.intertwiners κ W d τ` of linear maps \(T:\mathbb C^d\to\mathcal A\) with values
in \(W\) and \(T(\tau(k)x)=\kappa(k)T(x)\) is finite-dimensional.

## The statement

`HarrisAutomorphicLevelAdmissibleStatement D C` says: assume `D.IsDivision`, and let
\(\chi_0\) be a character of the positive real scalars, \(J\) a compact open subgroup of
\(GG(\mathbb A_f)\) (`CompactOpenLevel`) and
\(c : Z(\mathfrak g_{\mathbb C}) \to \mathbb C\) a function on the centre of
\(U(\mathfrak g_{\mathbb C})\). Let \(W\) be a subspace of \(\mathcal A\) with

1. \(W \subseteq \mathcal A_{\chi_0}\);
2. every \(\varphi \in W\) is fixed by right translation by every \(g \in J\);
3. every \(z\) in the centre acts on every \(\varphi \in W\) by the scalar \(c(z)\):
   `UniversalEnvelopingAlgebra.lift ℂ (D.automorphicLie C) z φ = c z • φ`.

Then \(W\) is admissible for \(K_\infty\): `PlaceComponent.IsAdmissible (D.automorphicKAction C) W`.

The subspace \(W\) is arbitrary subject to 1–3, so the statement is equivalent to the
admissibility of the largest such subspace, the \(J\)-fixed forms of \(\mathcal A_{\chi_0}\)
with infinitesimal character \(c\).

## Source

Borel–Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure Math.
33, part 1 (1979), §4.1–4.3, printed pp. 194–195. A simple element
\(\xi=\xi_\infty\otimes\xi_L\) of the global Hecke algebra (§4.1) has archimedean component
\(\xi_\infty\) the idempotent of a finite set of types of the chosen maximal compact subgroup
\(K_\infty\) of \(G_\infty\), and finite component \(\xi_L\) the normalized characteristic
function of an arbitrary compact open subgroup \(L\) of \(G(\mathbb A_f)\) (§3.2), so that
\(f*\xi_L=f\) means right \(L\)-invariance. An automorphic form of type
\((\xi,\mathcal J,K_\infty)\) (§4.2) is a smooth function \(f\) on \(G(\mathbb A)\) with
(a) left invariance under the rational points, (b) \(f*\xi=f\), (c) annihilation by an ideal
\(\mathcal J\) of finite codimension in \(Z(\mathfrak g)\), and (d) slowly increasing restrictions
\(x\mapsto f(x\cdot y)\) to \(G_\infty\) for \(y\in G(\mathbb A_f)\). By §4.3(i) these forms
make up a finite-dimensional space \(\mathcal A(\xi,\mathcal J,K_\infty)\); it is the adelic
transcription of Harish-Chandra's finiteness theorem (§1.6–1.7 there). In Borel–Jacquet,
\(J\) denotes the ideal, \(L\) the compact open subgroup and \(K_\infty\) a maximal compact
subgroup; here \(J\) is the compact open subgroup and \(K_\infty\) is the centralizer of \(h\).

The translation to the statement above uses the arguments of the Markdown of
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs` for
`HarrisAutomorphicCharacterFiniteLengthStatement` (the paragraphs on the twist \(\eta\), on the
compact quotient for a division algebra, and on the compact group \(K_c\)). Here the rational
points are those of the \(\mathbb Q\)-group \(GG\), so left invariance is under \(GG(\mathbb Q)\).

- **Compact types.** \(K_\infty\) is not compact: it is the product of the positive real
  scalars \(\mathbb R_{>0}\), which act on \(\mathcal A_{\chi_0}\) by \(\chi_0\), and the
  compact group \(K_c\) (`KottwitzReal.harrisCompactFactor D C`), which has index at most \(2\)
  in a maximal compact subgroup \(K_{\max}\) of \(GG(\mathbb R)\) containing it. So each
  \(K_{\max}\)-type contains finitely many \(K_c\)-types and each \(K_c\)-type occurs in
  finitely many \(K_{\max}\)-types.
- **Twist and growth.** If \(\mathcal A_{\chi_0}=0\) there is nothing to prove. Otherwise a
  nonzero form evaluated along an orbit of \(\mathbb R_{>0}\) shows that \(\chi_0\) is smooth,
  and \(\eta(g)=\chi_0(|\nu(g)|_{\mathbb A}^{1/2})\) (\(\nu\) the multiplier) is a character of
  \(GG(\mathbb A)\), trivial on \(GG(\mathbb Q)\) by the product formula, trivial on compact
  subgroups of \(GG(\mathbb A_f)\) and on \(K_c\), and equal to \(\chi_0\) on
  \(\mathbb R_{>0}\). Multiplication by \(\eta^{-1}\) carries \(\mathcal A_{\chi_0}\) onto the
  forms invariant under \(\mathbb R_{>0}\), preserves \(J\)-invariance and \(K_c\)-types, and
  carries the forms annihilated by the ideal generated by the \(z-c(z)\) (codimension at most
  one in \(Z(\mathfrak g_{\mathbb C})\)) to forms annihilated by another such ideal. Under
  `D.IsDivision`, \(GG\) is anisotropic modulo its centre, so
  \(GG(\mathbb Q)\mathbb R_{>0}\backslash GG(\mathbb A)\) is compact; the twisted forms are
  continuous functions on it, hence bounded, and so satisfy the growth condition §4.2(d).
- **Finite dimensionality.** By §4.3(i), applied to the twisted forms with \(L=J\), the ideal
  above and the finitely many \(K_{\max}\)-types containing a given \(K_c\)-type, and twisting
  back: for each \(K_c\)-type \(\sigma\), the \(\sigma\)-isotypic subspace \(\mathcal A[\sigma]\)
  of the space \(\mathcal A_{\chi_0,J,c}\) of \(J\)-fixed forms of \(\mathcal A_{\chi_0}\) on which
  \(Z(\mathfrak g_{\mathbb C})\) acts through \(c\) is finite-dimensional.
- **Intertwiners.** A continuous finite-dimensional representation \(\tau\) of \(K_\infty\)
  restricts to a semisimple representation of the compact group \(K_c\) with finitely many
  types \(\sigma\). A \(K_\infty\)-intertwiner \(T\) from \(\tau\) into the automorphic forms with
  values in \(W\subseteq\mathcal A_{\chi_0,J,c}\) is in particular a \(K_c\)-intertwiner, so it maps
  the \(\sigma\)-isotypic part of \(\mathbb C^d\) into the ambient isotypic space
  \(\mathcal A[\sigma]\) (and into \(W\)). Hence such \(T\) form a subspace of the
  finite-dimensional space \(\bigoplus_\sigma\operatorname{Hom}(\mathbb C^d[\sigma],
  \mathcal A[\sigma])\).
