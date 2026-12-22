# Global twisted transfer factors

The source for `Global.Twisted.deltaA` is R. Kottwitz and D. Shelstad,
*Foundations of twisted endoscopy*, Astérisque 255 (1999), §7.3, pp. 108–112
(`kottwitz-shelstad-1999-foundations-twisted-endoscopy`, PDF pp. 113–117).
The signs follow their *On splitting invariants and sign conventions in
endoscopic transfer*, arXiv:1201.5658v1, §§2–3 and 5.2–5.4, especially
(1.0.3) and (5.4.1) (`kottwitz-shelstad-1201-5658-v1-pdf`).

## Matches and local terms

Fix the elliptic datum and z-pair of §7.3. The formulas are indexed by a
type `X` of matches. For KS this is the locus of pairs $(\gamma_1,\delta)$
with $\delta\in G(\mathbb A)$ and $\gamma_1$ satisfying (7.3.2), whose image
is elliptic, strongly $G$-regular and a norm of $\delta$. A reference has
$\gamma_1$ global in the sense of (7.3.2), allowing the central cocycle.
Its $\delta$ can still be adelic. The definitions work on any indexing of
these matches. The index carries no test of regularity or rationality.
Those geometric conditions enter in obtaining the toral presentations below.

`Family.loc` is the map to the finite-place matching locus `Y v`.
`Family.ratio` uses `TwistedTransferFactor.RelativeTerms.rawRelative` in
`Langlands.Endoscopy.TwistedTransferFactor.Absolute` on this locus. For the
geometric model one takes `N.Pairs E` and the discriminant of
`Langlands.Endoscopy.TwistedTransferFactor.Raw`. At infinity one supplies
the four terms on matches and the formula uses the same
`TwistedTransferFactor.Convention.product` on `Transfer.FactorTerms`.
Writing $i,ii,iv$ for the ratios of the improved splitting term, root
term and discriminant, and $iii$ for the two-point pairing, the formulas are

$$R_{D,v}=i\,ii^{-1}\,iii\,iv,\qquad R'_{v}=(i\,iii)^{-1}\,ii\,iv.$$

The raw factors include $iv$ in **both** cases. The automorphism $\theta$
occurs in the norm and the torus complexes. The quasicharacters $\omega$
and $\lambda_{H_1}$ use the renormalized Langlands pairing for $D$ and the
classical one for the prime convention (2012, p. 14).
`Family.Absolute` specifies the ratios on matches. There is no value off
the matching locus in this formulation.

## Global toral presentations

`Reference` packages one match and the following localization data from the
proof of Lemma 7.3.A.

* The improved splitting class is global. Its diagonal adelic representative
  projects to the trivial cochain modulo global points. Its local evaluations
  give the values of $\Delta_I^{\rm new}$.
* `Orbit` uses `SimultaneousTransfer.rootArgument` from the local factors for
  the four cases of Lemma 4.3.A, pp. 36–37. For a global orbit put $z=N\alpha(\delta^*)$.
  The argument is $1$, $(z-1)/a$, $(z^2-1)/a$ or $z+1$ as prescribed there.
  It is a unit of the root field $K$. The character lives on
  $\mathbb A_K^\times/K^\times$. Its decomposition is required on **all** idèles,
  grouping the places over each place of $F$. The local root term is the
  finite product over the global orbits of these grouped evaluations.
* `det` is the nonzero ratio of the determinant arguments of §4.5.
  `detAbs` takes the normalized absolute value, using the square of the
  modulus at a complex place. The local discriminant is its positive square root.
* `obs` records the cycles for the obstruction of §6.3 and the dual element
  of §7.2. In the source these come from $(\nu(\sigma)^{-1},\delta^*)$
  modulo global points and $\kappa$ for the complex $[T_{sc}\to V]$,
  $V=(1-\theta^*)T$. `Classes.value` evaluates the pairing of (C.2.2).

`Duality` uses the complexes, cycles and pairings of
`Langlands.Endoscopy.Principal.TorusComplex`, with the absolute Galois group
of $F$ on the geometric side and a group `W` modeling the global Weil group
on the dual side. `Localization` distinguishes the adelic representative
from its projection to the quotient by global points. `Restriction` acts on
the two groups of cochains and carries cycles to cycles. The named premise
`Localization.Compatible` is compatibility of the adelic and local pairings
on all cycles, as used in (7.3.4)–(7.3.5). `Lift` specifies a representative
whose localized pairings are the given term at every place.

For two references, `Relative` carries $V_1,A_1$ and the adelic lift for
$\Delta_{III}$. In `Comparison` the maps `left` and `right` correspond to
(7.3.7) on the two summands, and `quotient` to (7.3.6). Each includes its
dual and the naturality law. The geometric cycle is the image of the
quotient of the two obstruction cycles. The two pullbacks of $A_1$ give
$\kappa$ and $\kappa_0$. These identifications are up to boundaries, as at
the end of p. 111. The definitions take the complexes, maps and cycle
identifications as data. They do not construct a z-pair, the local
correspondence or the comparison maps from reductive groups.

## Absolute normalization

Put $b(a)=\langle\operatorname{obs}(\delta_a),\kappa_a\rangle$ in the
pairing of (C.2.2). Then `Reference.weight` is $b_D(a)=b(a)$ or
$b'(a)=b(a)^{-1}$. With $n$ either convention, §7.3 gives

$$\Delta_{\mathbb A,n}(x;a)=\left(\prod_v R_{n,v}(x,a)\right)b_n(a).$$

`deltaA` uses `finprod`. Its interpretation as a restricted product requires
finite multiplicative support. On a global pair this is a consequence of
the toral presentation and compatibility of the pairings.
