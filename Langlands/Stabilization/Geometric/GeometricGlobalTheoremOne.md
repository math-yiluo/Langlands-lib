# The geometric coefficient comparison

`GeometricGlobalTheoremOneStatement` gives the coefficient conclusions of
J. Arthur, *A stable trace formula I. General expansions*, §7, Global
Theorem 1, with the inputs to the comparison specified below. It follows
*III. Proof of the main theorems*, §9, pp. 128–131, with a separate
argument for an archimedean set. We write $V$ for the **original** set
called $S$ in the statement of Global Theorem 1.

For a number field and a `HeckeSystem` at $V$, the two conclusions are

* `UnipotentComparison` gives $a^{G,\mathcal E}_{\rm ell}=a^G_{\rm ell}$
  on $\Gamma^{\mathcal E}_{\rm unip}$ and, for quasi-split $G$,
  $b^G_{\rm ell}=0$ on $\Delta^{\mathcal E}_{\rm unip}\setminus\Delta_{\rm unip}$.
* `EllipticComparison` gives the same equality on admissible elements of
  $\Gamma^{\mathcal E}_{\rm ell}$ and, for quasi-split $G$, the same
  vanishing on admissible elements of
  $\Delta^{\mathcal E}_{\rm ell}\setminus\Delta_{\rm ell}$.

The system fixes the group, central torus, character, Hecke space, bases,
coefficients and central Jordan data. It includes all archimedean places,
the central domain condition and triviality of the character on the bounded
subgroups outside $V$. The quasi-split inputs include regular orbital
normalization and a stable basis. To apply this to Arthur's data take
$V\supseteq V_{\rm ram}(G,\zeta)$. The statement specifies the consequences
of the place and induction hypotheses it needs through the following data.
It does not assert that arbitrary coefficient systems have these data.

## With a finite place

`AdmissibleTraceData` supplies the independent geometric expansions with
finite evaluated support, the spectral reductions with absolute convergence,
regrouping by $\|\operatorname{Im}\nu\|$, and (9.1)–(9.2). The proper
Levi coefficient comparison uses III (1.4). The local inputs are the
conclusions of Local Theorem 1′, including the singular weighted comparison
and the principal and nonprincipal stable assertions. These and the discrete
spectral comparison are used **after** the local induction. The trace data
also include the selected admissible parts for I (2.8), the support and
central translation laws and the descent inputs of II, Proposition 2.1
and Corollary 2.2. The proof needs these trace data only on admissible
tests, with the stable calculation restricted further to stably null tests.

`HeckeSystem.comparison` specializes (9.3) and (9.4) to $S=V$. Orbital
terms on the selected parts agree with the elliptic ones by the coefficient
range calculation. The unramified product is empty. Hecke coefficient
extraction uses the given finite place to localize the pointwise finite
translated sums, then separates the coefficients on the two test spaces.
Only one such place is used. The argument does not impose $V_{\rm fund}\subseteq V$.

## With only archimedean places

The inputs are elliptic support and descent at $V$ and one finite
exceptional set outside which `GoodPlaceData` are given. Infinitude of the
finite places supplies $q$ outside that set. The **same** $V\cup\{q\}$
works for every identity part, proper Levi and proper auxiliary in those
data. Each enlarged Hecke comparison is the preceding finite-place case.
`GoodPlaceData.unipotentComparison` uses the ordinary unipotent expansion
and its projection, invariant generation, transfer on individual stable
labels, Weyl multiplicities and the single-place identity of I §8. See
`UnipotentGoodPlace` and `UnipotentFlagTransport` for the precise ordinary
and auxiliary data. The ordinary rows and auxiliary reindexing are derived
before the rank induction at $V$. In particular no independence of
admissible tests at an archimedean set is assumed.

For the application, I Assumption 5.2(1) requires Conjecture 5.1 and the
standard Lie algebra analogue on the indicated families outside a finite
$V_{\rm fund}$ containing $V_{\rm ram}$, component by component. Part (2)
requires a local pair to arise from a global pair satisfying (1). By I
Lemma 5.3, pp. 71–72, this passes to inner twists of endoscopic groups
(add their ramified places), finite base change (places over the old set
and ramified places), and connected centralizers of rational semisimple
elements (enlarge to make the element admissible). Extension and quotient
by induced central tori are discussed separately before that lemma. The
common exceptional set must allow the single-place inputs and all the
specified transfer and compatibility data. Existence of those data does
not follow from Lemma 5.3 alone. The proof uses the rearrangement of I
pp. 139–140 at the added place and does not invoke Proposition 10.3 at $V$.

## Descent and induction

In both cases `UnipotentComparison.ellipticComparison` uses II, Proposition
2.1 for the noncentral parts and Corollary 2.2 for the central ones at
$V$. Compatibility of the regular normalization with central translation
preserves the kernel of stable evaluation. In the archimedean case this is
applied directly at $V$ after removing $q$.

III (1.2) and (1.3) concern smaller local derived dimension and smaller
split rank at equal dimension. Neither is invoked again once the local
conclusions are given. In addition to the proper Levi use of (1.4), the
return argument orders the global auxiliary groups by twice the derived
dimension plus one for a non-quasi-split group. This realizes the decreases
in (1.4) and the passage to the quasi-split inner form of (1.5) in the
equal-dimension case. The auxiliary identities at $V$ follow by this
induction. Extraction, central translation and the last descent use none
of (1.2)–(1.5) beyond their supplied inputs. There is no appeal to Global
Theorem 1′ for the current group.

`geometricGlobalTheoremOne_of` proves the assembly given the named
recursion, range, vanishing, Hecke comparison, invariant generation,
ordinary and test return, Weyl rearrangement, single-place and regular
translation statements. This module does not prove those statements.
