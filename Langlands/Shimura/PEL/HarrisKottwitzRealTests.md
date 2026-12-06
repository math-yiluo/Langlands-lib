# Real test functions for the Harris similitude group

`Langlands.Shimura.KottwitzReal.HarrisKottwitzRealTestsStatement` states the local
real input in Kottwitz (1992), §1 and §3. It takes central simple unitary data
`D`, Harris signature charts `C`, and a finite-dimensional algebraic
representation `ρ` over a field `L` embedded in \(\mathbb C\). The coefficient
representation \(\xi\) is the extension of `ρ` to \(\mathbb C\), assumed
irreducible on the complex points. The statement uses every such coefficient,
including those with singular highest weight. The Harris signatures have one
place of signature \((n-1,1)\) with definite signatures at the other real places,
so the complex dimension of the symmetric domain is \(d=n-1\).

## Real points and trace normalization

The group \(G=GG(\mathbb R)\) is `D.rationalInvolution.Points ℝ`.
The Lie algebra and \(K_\infty\) come from `D.archimedeanPair C`, with
\(K_\infty\) the centralizer of the Shimura homomorphism in \(G\).
The coefficient actions are `D.coefficientRepresentation ρ`,
`D.coefficientKRepresentation C ρ`, and `D.coefficientLie ρ`, as used in the
Library's cohomological automorphic forms on the actual similitude group.

Write \(\nu\) for the real multiplier and \(A^+=A_G(\mathbb R)^0\) for the
subgroup of diagonally embedded positive scalars \(r\,1\), of multiplier \(r^2\).
The quotient \(A^+\backslash G\) is realized by `normOne`, the subgroup
\(G_1=\{g:|\nu(g)|=1\}\) with its inherited topology and Borel sets.
For \(r(g)=\sqrt{|\nu(g)|}\), `normalized` represents the coset of \(g\) by
\(g_1=(r(g)\,1)^{-1}g\). This choice retains the negative multiplier component when
it exists. `TestFunction` gives a smooth function \(f\) on \(G\) whose restriction
to \(G_1\) has compact support and whose covariance is
\[
 f(r\,1\,g)=\chi(r\,1)f(g)\qquad(r>0),
\]
where \(\chi\) is the character of \(\xi\) on the full real centre \(Z(\mathbb R)\).

The same Haar measure \(\mu\) on \(G_1\) is used in the spectral and orbital
assertions. For a representation \(\pi\) with central character \(\chi^{-1}\),
the product \(f(g)\pi(g)\) is constant on \(A^+\)-cosets, as required for
Kottwitz's integration in §4, equation (4.1).
`RealRepresentation.HasTrace` requires vectorwise Bochner integrability
against \(\mu\) and a bounded trace-class operator \(T\) given by
\[
 Tx=\int_{G_1} f(g)\pi(g)x\,d\mu(g).
\]
Its value is the Hilbert-space operator trace of \(T\).

## The discrete-series packet and pseudo-coefficients

`RealRepresentation` is a continuous irreducible admissible Hilbert realization
of a representation of \(G\). Its Lie action is on the actual \(K_\infty\)-finite
subspace, differentiates the group action along `D.pointsExp C`, and satisfies
the compatibility conditions of `D.archimedeanPair C`. Equivalence of these
realizations intertwines the action of the full real group.
`IsDiscreteSeries` and `IsTempered` use unitarity on \(G_1\) and integrability of
the scalar coefficients \(\langle x,\pi(g)y\rangle\) of \(K_\infty\)-finite
vectors against \(\mu\). The exponents are \(2\) for discrete series and every
real \(p>2\) for tempered representations. This allows a nonunitary character
on the removed positive split centre.

The packet is a nonempty finite family of pairwise inequivalent essentially
discrete-series representations with central and infinitesimal characters of
\(\xi^\vee\). It exhausts the matching discrete-series classes that Kottwitz
identifies as one \(L\)-packet on p. 657. `HasDualInfinitesimalCharacter` compares
the scalar actions of \(Z(U(\mathfrak g_\mathbb C))\), using the negative
transpose of the differentiated coefficient action for \(\xi^\vee\).
For each packet member \(\pi_0\), the sign of its pseudo-coefficient \(f_{\pi_0}\)
is \((-1)^d\). Its trace is \((-1)^d\) at \(\pi_0\) and zero at all other
tempered classes with the fixed inverse central character. Among all irreducible
admissible representations with that central character, the trace vanishes
outside the matching infinitesimal character and is an integer within it.
These are the spectral assertions used in defining \(a(\pi_f)\) on p. 657.

## Stable orbital integrals

`IsSemisimple` tests diagonalizability in the actual placewise complex matrix
coordinates of \(G\). Over \(\mathbb C\), the similitude group is a product of the
multiplier torus with general linear groups. Its semisimple centralizers are
connected, so `IsStablyConjugate` uses conjugacy after the map on points to
\(\mathbb C\). `StableClassMeasures` enumerates exactly the real conjugacy
classes in a semisimple stable class. For each representative \(\delta\),
`orbitalIntegral` integrates over
\[
 H_\delta\backslash G_1,\qquad H_\delta=G_1\cap G_\delta(\mathbb R).
\]
The integrand at \(H_\delta x\) is \(f(x^{-1}\delta x)\). The definition
`orbitalTest` restores \(r(\delta)\,1\) after conjugating the normalized point.
`OrbitalMeasures` uses the Weil quotient of \(\mu\) by the Haar measure on
\(H_\delta\). The proposition requires integrability of every descended integrand.

The measure comparison is fixed by the common trace pairing
\[
 B(X,Y)=\sum_{\tau:E\to\mathbb R}\operatorname{Re}\operatorname{Tr}(X_\tau Y_\tau)
\]
on the skew-adjoint Lie centralizers, with the positive split direction removed.
`HasTraceDensity` prescribes the absolute density of \(B\) at the identity, up
to one positive factor \(c\) shared by the stable class and its compact inner
form. In a real basis \(b\) of dimension \(k\), the Haar measure of the
exponential image of the box \(|x_i|<\epsilon\), divided by \((2\epsilon)^k\),
tends to \(c\sqrt{|\det(B(b_i,b_j))|}\). The trace pairing on corresponding
complexified blocks is invariant under the inner identifications, giving
compatible densities in the signed sum and the volume. The assertion allows
every compatible choice and requires such measures to exist.

For a semisimple point \(\gamma\), ellipticity is the criterion
\(|z|^2=\nu(\gamma)\) for every eigenvalue \(z\) at every real place.
The involution pairs \(z\) with \(\nu(\gamma)/\overline z\).
A fixed eigenvalue contributes a unitary block of signature \((p_z,q_z)\)
and symmetric-domain dimension \(p_zq_z\). Only the distinguished place has
a negative direction. There the contribution is \(m_z-1\) if the eigenspace
contains a negative-norm vector, where \(m_z\) is its dimension.
The quasi-split unitary block contributes
\(\lfloor m_z/2\rfloor(m_z-\lfloor m_z/2\rfloor)\).
Pairs of nonfixed eigenvalues give complex general linear factors, already
quasi-split. `centralizerSign` thus uses Kottwitz's sign
\(e(H)=(-1)^{q(H^\ast)-q(H)}\), where \(q\) is half the real dimension of
the symmetric space for the derived group and \(H^\ast\) is the quasi-split
inner form. In the compact inner form the actual unitary contributions are
zero, giving `compactFormSign`.

For an elliptic class `CompactFormMeasure` realizes \(A^+\backslash I(\mathbb R)\)
as the centralizer of a point in the product of definite unitary groups. Its
point has the same placewise characteristic polynomials as the normalized
elliptic point. This construction also applies when that point has repeated
eigenvalues. The signed sum of the ordinary orbital integrals is zero on the
nonelliptic classes and, on elliptic classes, is
\[
 \operatorname{Tr}(\xi(\gamma))\,
 \frac{e(I)}{\operatorname{vol}(A^+\backslash I(\mathbb R))}.
\]
The numerator evaluates \(\xi\) at the original point \(\gamma\).
The denominator is the positive Haar mass of the compact inner form on the
quotient. The same formula holds for the packet average.

## The Euler–Poincaré trace

For a packet with \(m\) members, `packetAverage` is the pointwise average of the
signed functions. `relativeCohomology` uses the tensor actions on the actual
\(K_\infty\)-finite vectors and on \(\xi\), in the relative Lie algebra complex
of `D.archimedeanPair C`. For every irreducible admissible \(\pi\) with central
character \(\chi^{-1}\), the cohomology is finite-dimensional, and the same
integrated trace against \(\mu\) is
\[
 \operatorname{tr}\pi(\overline f)
   = \frac{\sum_{i=0}^{2d}(-1)^i
       \dim_{\mathbb C}H^i(\mathfrak g_\mathbb C,K_\infty;\pi\otimes\xi)}
     {m\,|\pi_0(G/Z(\mathbb R))|}.
\]
`componentCount` uses the connected components of the quotient by the full real
centre. The packet and the trace are for representations of the full real group.
The relative cohomology uses their restrictions to \(K_\infty\) and the associated
Lie action.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665, `kottwitz-1992-lambda-adic-simple-shimura`.
  Section 1 on printed pp. 654–655 defines the group, Shimura homomorphism,
  centralizer, and coefficients. Printed p. 657 defines the matching packet,
  the signed pseudo-coefficient and its integer traces. Section 3 on pp. 658–659
  gives split-centre covariance, Lemma 3.1, the averaging formula and
  Lemma 3.2 with \(N\). Section 4 on p. 660 gives the operator and central
  character convention in equation (4.1). PDF page numbers are printed page
  numbers minus 652. [Original article](https://doi.org/10.1007/BF02100620)
- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
  réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. Proposition 1.1 and Theorem 1.2(ii)
  give the pseudo-coefficient and Euler–Poincaré trace inputs. The remark on
  p. 387 treats a noncompact centre.
  [Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)
- R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275
  (1986), 365–399, `kottwitz-1986-elliptic-singular-terms`. Sections 9.1–9.2 on
  printed pp. 391–392 give the ordinary quotient integrals, signed stable sum
  and compatible measure convention used for elliptic semisimple classes.
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups`. Section 2.9, Lemma 2.9.3
  provides the singular semisimple comparison used in Lemma 3.1, with the
  sign convention translated in the stable sum.
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)

The negative-transpose coefficient action uses `Langlands.Archimedean.contragredientLie`.
