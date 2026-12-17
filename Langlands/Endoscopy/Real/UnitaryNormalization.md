# From the real unitary norm formula to Whittaker transfer

Use `Langlands.Endoscopy.Real.Unitary` and the trivial-character standard
embedding of [UnitaryBaseChange](UnitaryBaseChange.md). The datum is simple
and $d$ is a discrete parameter for the quasi-split $U(N)$, $N=n+1$.
There is no auxiliary character on the restriction. The two normalizations
must be compared on **both** the representation and the test transfer.

Write $A_C$ for the comparison extension and $W$ for the Whittaker
extension. Define $a$ by $\ell A_C=a\ell$, and $b$ by multiplying the
norm rows by $b$ to get the Artin rows. Put $p=\lfloor N/2\rfloor$,
$q=N-p$ and $e=(-1)^{pq}$. The outstanding calculation for these choices is

$$
                       ab=e.
$$

`ScalarComparisonStatement` isolates it, including the existence of the two
multipliers with those meanings. `NormalizationReductionStatement` is the
conditional theorem target that uses it. Both are propositions. The checked
bridges below give the two values to be compared and the passage between
matching tests and equality of forms.

## Spectral side

`LinearSide` requires `HasWeights d.param m` for the restriction giving
`d.image`. In `angular`, position $i$ induces from $(z/|z|)^{m_i}$. The
smooth model is identified by an equivariant linear isomorphism with
`Archimedean.principalSeries` in the right translation convention. This
includes the square root of the upper Borel modulus, using
$|z|_{\mathbb C}=|z|^2$. Positions beyond the first $N$ are unused. The
supplied realization includes an equivariant dense injection into an
irreducible unitary `HilbertRepresentation`. It is an input that this
is the intended smooth realization of complex base change.

Use a nontrivial unitary additive character $\psi$ of $\mathbb R$. The
upper unipotent character applies $\psi\circ\operatorname{Tr}_{\mathbb C/\mathbb R}$
to the sum of the simple entries. `pinned` specializes the invariance
under the signed twist. `WhittakerTwist` requires a nonzero functional
$\ell$ with this equivariance, intertwining by $W$ and $\ell W=\ell$.
We require its coefficient map to be injective and $W$ to extend to a
bounded operator. In applying Mok (3.2.1)–(3.2.3), take the continuous
Whittaker functional on the smooth vectors. The module uses its algebraic
equations and separation, leaving continuity and existence to that realization.

`Packet` ranges over a nonempty finite type of occurrences. Each carries an
irreducible unitary representation of `groupU`. An occurrence and an
equivalence class have different types. The given relation `belongs` for
$d$ must hold precisely on the represented classes, with distinct occurrences
inequivalent in this discrete case. Supplying the actual discrete packet is
an external input. There is no quotient by an outer automorphism here.

For each representation, `Integrated` requires a linear family of trace-class
operators whose action is the vector integral against the specified Haar
measure. `Integrated.trace` uses `operatorTrace` after precomposition by
the bounded operator. Linearity in the test uses the trace-class ideal and
trace linearity. In particular, with the test on the coset written
$f(\delta)=\widetilde f(\delta\theta)$, the two distributions are

$$
 N_W(f)=\operatorname{tr}(\Pi(f)W),\qquad
 P(h)=\sum_{i\in\mathrm{Occ}}\operatorname{tr}(\pi_i(h)).
$$

`Packet.sum` assigns coefficient one to each occurrence, as in the
trivial Arthur factor with identity component-group element in Mok
(3.2.11). `StableSumStatement` asks for $S$ on the stable orbital quotient
with $S([h])=P(h)$ for all $h$. `WhittakerIdentity` asks for $N_W(f)=P(h)$
for every matched pair. `StandardCharacterStatement` asks for both. This
is the pullback in (3.2.7)–(3.2.8) for this single embedding with the
trace of (3.2.6). The two-factor rule (3.2.9) concerns composite data.
Uniqueness from the twisted pullback alone would require image control as
in Remark 3.2.2. The present identity uses the specified packet sum.

## Orbital side

`TestModel` realizes each `Tests` space as continuous compactly supported
functions in a fixed Haar coordinate. Use the Borel measurable structures
(`borel _`) and the Haar measures corresponding to coordinate one in
`Tests.haar`. For the full application take the smooth test spaces in the
character and transfer theorems. The Lean comparison works on any common
test spaces satisfying its hypotheses. It neither supplies smoothness from
continuity nor extends a result on a smaller space by density.

`IsOrbital` uses `TwistedSpace.ofAut` and the left centralizer quotient,
with a centralizer Haar measure also right invariant, and
`QuotientIntegration.IsCompatible` for the quotient measure. The orbit
is $x^{-1}\delta\theta(x)$, or $x^{-1}\gamma x$ on the target. `Geometry`
uses separable characteristic polynomial of $\delta\theta(\delta)$ and of
$\gamma$ for the regular loci. The target integral sums over the ordinary
classes in the complex conjugacy class of $\gamma$, each once. Norm
correspondence in the Artin rows is conjugacy of $\delta\theta(\delta)$
to $\gamma$ in $GL_N(\mathbb C)$. Representatives, completeness of the
test families needed in an application, and mutually compatible choices of
centralizer measures across corresponding classes must be supplied.

Use raw orbital integrals here. `Factors.artin` multiplies the terms in
AGIKMS F.7 in the order

$$
 \Delta_A=\epsilon(\psi)\,(\Delta_I^{\mathrm{new}}\Delta_{III})^{-1}
             \Delta_{II}\Delta_{IV}.
$$

`Geometry.coefficient` includes any positive index factor for these
coordinates. The terms are inputs for the pinned datum and its Artin
conventions. Their construction and their identification with the corrected
factors are external. Mok pp. 39–40 instead incorporates the discriminant
square roots in the invariant orbital integrals. On converting between the
two conventions count $\Delta_{IV}$ only once. In particular, never add
another discriminant ratio to the displayed raw-integral formula.

`Geometry.Matches` equates stable orbital values with `Matching.row`.
`Matching.IsTransfer` for $T_A$ and `Matching.Determines` are hypotheses.
`Geometry.matches_iff` proves that matching is equivalent to
$[h]=T_A[f]$. Indeed, choose a representative of the difference in the
target quotient and use vanishing on the regular rows to put it in the
kernel. The reverse implication evaluates the transfer on those rows.
Thus `Geometry.pair` uses `LocalFormPair.ofTransfer` on the actual source
tests with `twisted` equal to $N_W$ and `stable` equal to $S\circ T_A\circ
\mathrm{classOf}$. `identity_iff_pair` proves equivalence of their equality
with `WhittakerIdentity`, assuming `Packet.IsStableSum`. In one direction
it picks a representative of $T_A[f]$. This only needs surjectivity of
`classOf`.

## What Clozel gives

For the compact conjugation $\tau(g)={}^t\bar g^{-1}$ use the operator
$A_\tau$ acting as identity on the minimal compact type for the derived
group. For $\theta=\operatorname{Ad}(\Phi)\tau$ the operator in Clozel,
pp. 102–103, takes the form

$$
 A_C=\omega_{\rm compact}(\Phi\tau(\Phi))^{-1}\Pi(\Phi)A_\tau,
 \qquad \Phi\tau(\Phi)=(-1)^{N-1}I.
$$

Here the central character belongs to the compact **inner form** member.
The minimal type of the complex representation uses the angular weight
$m$, while the compact member uses $m/2-\rho$ with $\rho$ the half-sum
of positive roots. Theorem 7.2 gives the regular twisted character for this
involution as $e$ times the stable character at the norm. The quasi-split
case includes all twisted regular elements. The sign is the parity of
half the real dimension of the symmetric space modulo centre, namely
$pq$ for $U(p,q)$. Regular character values here mean densities. The
individual group operators need not have a trace.

`ComparisonOperator` accepts any such smooth intertwining involution with
bounded extension on this globalization. To specialize, use the operator
above with the same $m$ and the same realization. The minimal-type
normalization has to be provided from the compact comparison. Nothing in
this interface infers it from generic intertwining.

`NormTransfer` makes **additional** geometric assumptions. It supplies rows
supported on norms, their transfer $T_C$ and a norm representative $\nu$
on a conull regular set. Its coordinate is fixed independently of $d$.
For every function $\Theta$ stable on regular classes and all tests with
$[h]=T_C[f]$, `push` requires, whenever both integrands are integrable,

$$
 \int f(\delta)\Theta(\nu(\delta))\,d\delta
    =\int h(\gamma)\Theta(\gamma)\,d\gamma.
$$

Construction of these rows and this integration formula, including the
Jacobian and measures, is a separate obligation. In particular Clozel's
pointwise identity on its own does not furnish this transfer. For a stable
packet density, `Packet.HasDensity` and `ComparisonOperator.HasNormDensity`
require the ordinary and signed pullback trace formulas including
integrability. To use the regular comparison one needs the character
density realizations and their almost-everywhere identification. With these
hypotheses `integrated_of_densities` applies `push` and proves
`IntegratedComparison`, namely $N_C(f)=eP(h)$ when $[h]=T_C[f]$.

## The normalization gap

`OperatorMultiplier` measures $a$ on $\ell$ alone. Applying the equation
twice gives $a^2=1$ (`square`). The coefficient map compares $A_Cv$ and
$aWv$ at every $\theta(g)$ by intertwining and normalization. Injectivity
gives equality on smooth vectors. Density and continuity then give
$A_C=aW$ on the Hilbert space (`op_eq`), hence $N_C=aN_W$ by
`trace_eq`. In the other direction $W=a^{-1}A_C$.

`GeometricMultiplier` measures $b$ on the coefficients of the orbital rows
alone. Linearity and determination on the quotient prove
$T_A[f]=bT_C[f]$ (`transfer_eq`). Thus the **test** in the stable form
is multiplied by $b$. With the stable sum and the integrated comparison,
`pair_values` proves

$$
 a N_W(f)=e S(T_C[f]),\qquad S(T_A[f])=b S(T_C[f]).
$$

The residual factor on the character relative to Artin transfer is
$e/(ab)$. The general reduction asks to substitute $ab=e$, cancel the
nonzero $a$, and apply `identity_iff_pair`. It never divides by a packet
value. The scalar comparison is a problem for the chosen genuine operator
and geometric data, with no assertion that arbitrary choices satisfy it.
In particular, no Whittaker transfer identity is assumed to fix the scalars.

AMR §11.5 and (11.7) consider the principal embedding. Footnote (2) on
p. 1088 explicitly flags the minimal-type issue. In Appendix A, (A.1)
puts a spectral factor on the stable character and Theorem A.5 gives one
in the setting treated there. Applying that global argument to the unitary
case would require its unitary inputs and compatible normalizations. This
comparison uses the Clozel route and leaves the independent scalar
calculation open. It treats neither varying embeddings in AGIKMS E.4.1
nor nondiscrete descent.

## Sources

* `agikms-2410-13504-v3-pdf`, Appendix E.2–E.3, pp. 197–199, and F.7, p. 212. SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* `mok-1206-0882-v5`, §§2.1–2.2, pp. 6–13, §3.1, pp. 39–42, §3.2, pp. 45–49, (3.2.1)–(3.2.3), (3.2.6), Theorem 3.2.1(a)–(b) and Remarks 3.2.2–3.2.3. SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* `clozel-1982-changement-base-temperees-reels`, Ch. 1 §§3–4, pp. 50–52, Ch. 6, Propositions 6.5–6.6, p. 93, Ch. 7, pp. 102–105, Theorem 7.2, and pp. 107–109. SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`.
* `arancibia-moeglin-renard-2018-paquets`, §§11.5–11.6, pp. 1086–1088, (11.2), (11.7) and footnote (2), Appendix A, pp. 1089–1090, (A.1), and Theorem A.5, p. 1102. SHA-256 `bcfeb179c68178b3dc107558cf6ee46535bda814f6eaf86928e5df0a90d3c296`.
