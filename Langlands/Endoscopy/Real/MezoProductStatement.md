# The real product character before global cancellation

In [A, E.2–E.3, p. 197] take two simple twisted endoscopic factors with
discrete real parameters. For a twisted test $f$, write $N(f)$ for the
Whittaker-normalized general linear trace and $S(T[f])$ for the stable
product evaluated on its transfer. The local conclusion sought here is

$$
  N(f)=c\,S(T[f]),\qquad c\in\mathbb C^\times,\qquad
  S(T[f_0])\ne 0\ \text{for some available } f_0.
$$

The extra witness is needed for cancellation. The module states three
conditional propositions in `Langlands.Endoscopy.Real` and proves a
singleton calculation. It leaves the value asserted by [A, Lemma E.3.1],
the global argument and reduction by descent open. The stable product and
the direction of comparison come from [Ar, §2.2, (2.2.1)–(2.2.4)] and
[U, §3.2, (3.2.6)–(3.2.9)]. In the latter setting the ambient parameter
uses the specified embedding $\xi$. Neither classification identity is an
input to the reduction.

## The two factors and the product

The data below are in the namespace `Mezo`. Take `ordinary` for
$GL_n(\mathbb R)$ and `conjugateDual` for $GL_n(\mathbb C)$ as a real
group. In each case $n=n_1+n_2$ is the sum of the two positive standard
degrees. In the first case use the two factors $G_S,G_O$ of [A, p. 197].
In the second use $U(n_1),U(n_2)$ with their chosen endoscopic embedding
as in [U, Theorem 3.2.1(a)].

* `Factor` takes the discrete domain and the stable packet forms on the
  factor's stable orbital quotient as inputs. For `SimultaneousTransfer.Tests`
  the quotient is by the intersection of the kernels of the indicated
  orbital forms. Fix Haar coordinates throughout.
* `Parameters` uses Weil forms of the $L$-groups and one section
  $\phi:W_{\mathbb R}\to\mathcal D$ of the endoscopic extension. Its two
  projections over $W_{\mathbb R}$ land on the given discrete domains.
  The auxiliary and ambient parameters are $\xi_1\phi$ and $\xi\phi$,
  required to lie in the supplied admissible tempered domains. Thus
  discreteness is imposed on each factor. The ambient image may be
  induced. For example, an application must supply the identification of
  $\mathcal D$ with the product over $W_{\mathbb R}$, the actual embeddings,
  any twists in them, and the admissibility and packet identifications.
  Lean records the homomorphisms, projection identities and memberships.
  Simplicity, the correct domains, topology of the $L$-maps and the local
  Langlands correspondence are external to these records.
* `Parameters.left` and `.right` evaluate the two families at the
  projections. `Parameters.tensor` lifts their bilinear product to the
  algebraic tensor product. `tensor_pure` computes its value
  $S_1(x)S_2(y)$ on $x\otimes y$. Denote the lift by $s$.

`ProductTests` supplies the stable orbital quotient $Y$ of the available
auxiliary tests, a topology on $Y$ and a linear map $j$ from the algebraic
tensor product with dense range. In an application $j$ realizes products
of tests in the chosen central-character model. This requires proving
descent through both factor kernels and the asserted density, or proving
that finite sums span. Any restrictions on the tests, such as outer
invariance in the even orthogonal case, must be respected in each of
these identifications. `ExtendsProduct` means continuity and $S j=s$.
The comparison below supplies existence. Density alone would only
address uniqueness. No decomposition of a general transfer into pure
tensors is assumed.

## Measures, auxiliary center and stable descent

`Source` uses smooth compactly supported functions in the chart
$x\mapsto x\theta$. `Auxiliary` uses smooth functions on $H_1(\mathbb R)$
with support compact modulo its specified central subgroup $Z=Z_1(\mathbb R)$.
Each test realization is linear. The spaces can be restricted to the
available tests. The charts, Haar measures $dx,dh$ and test realizations
must give the intended Lie groups and measure coordinates.

`QuotientVolume` uses subgroup Haar measure invariant also on the right,
and a nonzero regular right invariant measure on the left quotient,
with `QuotientIntegration.IsCompatible`. For compactly supported
continuous functions the integral of the subgroup average over the
quotient equals the group integral. This convention is used for $Z$ and
for the full point centralizers. `Orbit` integrates
$f(x^{-1}\delta\theta(x))$ on the latter quotients, with $\theta=1$ on
the auxiliary group. The twisted coordinate is one such integral. The
stable coordinate is the sum over the rational classes in the stable
class. The records require integrability and the given orbital equations.
Correct regular representatives, completeness of the class lists and
compatibility of corresponding centralizer measures across groups must
be established in the application. In particular, changes from connected
to full centralizers require the appropriate indices.

As in [M, (3.6), p. 7 and §4, p. 11], apply the specified reciprocity
map to $p\xi_1\phi$ to obtain $\lambda$ on $Z$. Identify this with the
character of the chosen auxiliary extension. The test transforms by
$\lambda^{-1}$. Each member of the finite auxiliary packet at
$\xi_1\phi$ has central action $\lambda$, and its supplied character
function transforms by $\lambda$. The members are irreducible and
pairwise inequivalent. `Auxiliary.integrand` proves that these factors
cancel and descends the product. Thus `Auxiliary.integral` is

$$
 I(g)=\int_{Z\backslash H_1(\mathbb R)}
       g(h)\sum_{\rho\in\Pi_{\xi_1\phi}}\Theta_\rho(h)\,d\dot h .
$$

Centrality identifies this quotient with the one in [M, Theorem 6.7].
One must supply the actual packet enumeration and Harish-Chandra
character representatives, with compatible values on the exceptional
set, and prove convergence. The central transformation law alone does
not characterize these functions.

`Auxiliary.PacketComparison` requires convergence, a continuous linear
form $q$ on $Y$ with $q([g])=I(g)$, and a unit $\eta$ (`scale`) with
$q(j(x\otimes y))=\eta S_1(x)S_2(y)$. This is a stable packet and
measure comparison **on the endoscopic side**. It includes comparison
of the auxiliary quotient measure with the product convention.
`PacketComparison.product` is $S=\eta^{-1}q$.
`MezoProductExtensionStatement` asks that it extend the product uniquely.
The intended argument tests the composition on pure tensors and uses
continuity and density to identify any two extensions into $\mathbb C$.

## Geometric and spectral conventions

`Coeff.θ` uses `glTwist`, conjugating the inverse transpose of
$\sigma(x)$ by the signed antidiagonal matrix. Here $\sigma$ is the
identity or complex conjugation respectively. Fix the upper pinning of
[A, pp. 16–18] and a nontrivial continuous unitary additive character
$\psi$ of $\mathbb R$. `Coeff.χ` applies $\psi\circ\operatorname{Tr}_{E/\mathbb R}$
to the sum of adjacent upper entries. `Source.Normalized` requires an
isometric involution $W$ intertwining the action with its twist and
fixing a nonzero continuous Whittaker functional on smooth vectors.
For the tempered generic member one must identify this model with the
normalized extension used for [Ar, (2.2.1)] or [U, pp. 45–47]. If a
standard module is used, this includes normalized induction with
$\delta_P^{1/2}$ and compatibility on passage to the desired member.

Use trivial twisting **character** $\omega=1$ throughout, retaining the
automorphism $\theta$. `Transfers` imposes [M, (3.14), p. 10] in two
normalizations. Write $X$ for the twisted orbital quotient. In each
strongly ambient-regular stable coordinate $j$, `Matching.IsTransfer`
evaluates the transferred class by a finite row of twisted orbital
integrals. For $T:X\to Y$ the coefficient vanishes off the norm
correspondence. On a matching pair it is nonzero and `ArtinFactors.value`
is the corrected Artin factor of [A, F.7, p. 212],

$$
  \epsilon\,(\Delta_I^{\rm new}\Delta_{III})^{-1}
       \Delta_{II}\Delta_{IV}.
$$

Use the Artin epsilon factor and the pairing conventions specified there
(Artin Tate–Nakayama and Deligne Langlands in the pieces). The orbital
coordinates here are unweighted. Count the discriminant term only once.
For Mezo's transfer $M:X\to Y$, `convert` requires that after identifying
the characters, classes, representatives and orbital measures its rows
equal $\gamma$ times those of $T$ for **one** unit $\gamma$ (`ratio`).
For example, if the original twisted integrals are $u_k$ times the fixed
ones and the original stable rows are $v_j$ times the fixed ones, the
original factor in row $j$, column $k$ enters with multiplier $u_k/v_j$.
The equality with $\gamma$ times the Artin row must be checked after
such conversions. No scalar conversion for arbitrary choices is asserted.
The norm relation, factor pieces and comparison for the actual data are
inputs. `Matching.Determines` imposes separation on the target quotient
by these regular coordinates. Consequently the expected comparison of
maps has direction $M=\gamma T$.

Both transfers must exist on the chosen spaces. [S, §2, Theorem 2.1 and
Corollary 2.2] distinguishes Schwartz transfer from the compact support
version with the prescribed central transformation. The discussion on
p. 1926 cautions about the additional requirement of preserving
$K$-finiteness. Applications with restricted tests must establish the
matching and stable determination hypotheses there. In applying [M] one
also needs the endoscopic and norm hypotheses including (3.10), discussed
on pp. 4 and 9, and compatibility with the chosen splitting.

`Spectrum` enumerates the ambient packet at $\xi\phi$ up to continuous
linear intertwining equivalence, without repetitions. Its members are
irreducible and unitary. On each contributing member `U` is nonzero
and satisfies $U\pi(x)=\pi(\theta(x))U$ as in [M, (4.9)].
`Source.HasTrace` uses `HasTwistedTraceOn` on the full group with the
pushforward of $dx$ to the top subgroup. It requires integrability on
each vector and the trace of a trace-class operator

$$
 \Theta_{\pi,U}(f)=\operatorname{tr}\left(\int f(x\theta)\pi(x)U\,dx\right).
$$

The operator is on the right. A zero-weight term may use the zero operator.
For a fixed finite enumeration, choices of intertwiners and spectral
factors $D_k$, `TemperedSum` states the needed specialization of
[M, Theorem 6.7, p. 36] with convergence and

$$
   I(g)=\sum_k D_k\,\Theta_{\pi_k,U_k}(f)
        \qquad\text{whenever }[g]=M[f].
$$

This is a named hypothesis for compatible data. To move from one
transferred representative to all of them use the stable descent of $I$.
The sum itself, identification of the representations and factor choices,
and realization of the required operators on the indicated Hilbert models
remain inputs. [M, p. 4] discusses the choice of spectral factors. The
2014 text used here differs in edition from the 2016 reference in [A].

## Direction, detection and transport

`Isolated` selects $k$ with all other weights zero and compares
$U_k=aW$ for a unit $a$ on the same model. In particular, any equivalence
of models must already have been applied. $N$ computes the trace for $W$.
`pair` exports `LocalFormPair.ofTransfer` with twisted form $N$ and
stable form $f\mapsto S(T[f])$ on the original twisted tests.

`MezoProductStatement` asks for the map and trace comparisons, the
collapse of the sum and $D_k\ne0$, then the nonzero unique scalar and
`HasNonzeroTest`. Indeed the expected equations on a representative of
$M[f]$ are

$$
   \eta\gamma\, S(T[f])=q(M[f])=D_k a\,N(f),\qquad
   c=\frac{\eta\gamma}{D_k a}.
$$

`Detects` offers two sufficient inputs.

1. Supply $D_k\ne0$ and $N(f_0)\ne0$ for some available test.
2. Supply a finite tensor sum $t$ with $s(t)\ne0$ and $j(t)$ in the
   image of $f\mapsto T[f]$. A preimage gives the stable witness, so the
   displayed equation also forces $D_k\ne0$ in this case.

Nonvanishing somewhere on $Y$ alone would leave the transfer image
uncontrolled. In [M, §6.4] all spectral factors can vanish in the absence
of norms. Neither branch assumes a general nonvanishing theorem.

`LocalScalarTransportStatement` asks that a linear equivalence pulling
both forms of a second pair back to those of the first transport the
witness and proportionality, and force every scalar for the second pair
to equal the first. Evaluate at the transported witness for uniqueness.
For identical auxiliary real data one must synchronize measures,
transfer, packet and normalized extension to justify these two pullbacks.

`SingletonData.scaled` proves the special case with `Unit` as spectral
index, $U=iW$, $D=-1$, $\eta=\gamma=1$ and a nonzero test for $N$.
`SingletonData.spectrum` obtains the scaled trace by evaluating the
original vector integral at $iv$ and scaling its trace-class operator.
The proof identifies the two transferred classes by stable determination,
chooses a quotient representative and applies the assumed `TemperedSum`.
It gets $N=i S(T[-])$ by $i^2=-1$ and uses the same test for the stable
witness. The calculation is independent of the three general targets.
The numerical choices test the direction of the formula and carry no
claim about which factors occur for a particular packet.

## Sources

* **A** — Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 16–18, 197–198, 212. `agikms-2410-13504-v3-pdf`, `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* **Ar** — Arthur, *The Endoscopic Classification of Representations*, §2.2, pp. 62–65. `arthur-2013-endoscopic-classification`, `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* **U** — Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §3.2, pp. 45–48. `mok-1206-0882-v5`, `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* **M** — Mezo, *Tempered spectral transfer in the twisted endoscopy of real groups*, 2014 version, pp. 4, 7, 9–11, 17, 34–36. `mezo-tempered-spectral-transfer-2014-pdf`, `456012d8a1108939d6d5bf029d7fa263a5936d84fe47468edead73e3947f9d50`.
* **S** — Shelstad, *On geometric transfer in real twisted endoscopy*, §2, pp. 1924–1926. `shelstad-geometric-transfer-2012-pdf`, `bb761039f921423ff2ee994a65489ec1dd3935179f4109875b397f7721832a4d`.
