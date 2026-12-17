# One auxiliary real class in two totally real fields

`Langlands.Endoscopy.Real.ProductGlobalization.SynchronizationStatement`
formulates the parameter step (♭) in the proof of AGIKMS, Lemma E.3.1.
Fix a discrete real parameter $\phi$ for a composite twisted endoscopic
datum, a regular starting infinitesimal character $\mu$, a separation bound
and a desired auxiliary central character. For totally real fields $K,L$
of degrees $d,d+1$ with $d>1$, fix real places $u,t$ respectively. The
conclusion `Synchronized` requires two global parameters specializing to
$\phi$ at $u,t$ and **one** discrete real class $\phi_{\rm gen}$ with
infinitesimal character $n\mu$ such that

$$
\dot\phi_{K,v}=\phi_{\rm gen}=\dot\phi_{L,w}
\qquad(v\mid\infty,\ v\ne u,\quad w\mid\infty,\ w\ne t).
$$

The implication has three mathematical inputs.

* `SingleFieldStatement` for each field gives a cutoff. At every
  admissible scale above or equal to that cutoff it supplies a `Lift`
  satisfying `Prescribed`. The field, place, local and global
  interpretation of labels and central tests are fixed before the cutoff.
* `CommonScales` gives arbitrarily large positive integers admissible for
  **both** fields. Its witnesses involve only local parameters, separation
  and central compatibility. Even two unbounded sets of scales can have
  empty intersection.
* `IdentificationStatement` identifies two discrete standard classes in
  the fixed real image with the same marked weights and central character.

Take a common admissible scale at least the maximum of the two cutoffs.
Each resulting auxiliary component meets the identification criterion
with the local witness in the first admissibility condition. That witness
can therefore serve as $\phi_{\rm gen}$ throughout. This is a conditional
reduction. The module states the general targets and checks two particular
steps below. It gives no unconditional construction of the lifts or
of the common scales.

## The marked datum and the real classes

In Arthur's notation (§1.2), `Shape` records a list of standard
constituents indexed by $i\in\operatorname{Fin}(r)$. Symplectic planes
give total dimension $N_S$, orthogonal planes and lines give $N_O$.
Both are positive, $N_S$ is even and $N=N_S+N_O$.
`Shape.twist` uses `Langlands.Endoscopy.glTwist` with trivial field
automorphism. The group on the symplectic side is split
$\mathrm{SO}(N_S+1)$. On the orthogonal side it is
$\mathrm{Sp}(N_O-1)$ for odd $N_O$ and quasi-split
$\mathrm{SO}(N_O,\eta)$ for even $N_O$. The product $\eta$ of the
standard determinants specifies the embedding twist in odd dimension
and the discriminant character in even dimension. `Shape.eta` is its
real sign. `Shape.DiscreteSeries` requires $\eta(-1)=(-1)^{N_O/2}$
in even dimension, the real form admitting discrete series.

`RealSum` is a `GlobalGL.FormalSum` of local $\mathrm{GL}$ classes for
`RealWeil`. A `Model` exhibits a representative. A line is trivial on
$\mathbb C^\times$ and has value $\epsilon=\pm1$ at $j$. On a plane
the matrices are

$$
z\longmapsto\operatorname{diag}(a,a^{-1}),\qquad
a=(z/|z|)^k,\qquad
j\longmapsto\begin{pmatrix}0&1\\(-1)^k&0\end{pmatrix}.
$$

`Kind.Weight` uses $k=2\mu_i$, zero for a line, positive even for an
orthogonal plane and odd for a symplectic plane. The respective determinant
signs are $\epsilon,-1,+1$. `Discrete` requires these models, a generic
sum of degree $N$ without repetitions, the discrete series condition
and `RealData.inImage`. This follows the constituent description of
Arthur §6.1, pp. 303–304. In particular the two distinct lines in the
even orthogonal case with one fewer plane are allowed. The line signs,
including any odd-dimensional embedding twist, are fixed when varying
the weights.

The marking orders the constituents for prescribing their components.
`assemble` forgets order. Equality in the conclusion is multiset equality
of standard classes, the coordinates for Arthur's tilde convention.
In even orthogonal dimension conjugation by the full orthogonal group
is allowed. The coordinates carry no orientation of a special orthogonal
lift. Interpreting these coordinates as actual parameter classes requires
the marked image and the comparison with that outer quotient.
`IdentificationStatement` concerns this fixed image and the whole marked
list, including the kinds and line signs. It makes no uniqueness assertion
for arbitrary parameters with equal unmarked infinitesimal character.

`Problem` includes a discrete realization of the initial weights by
$\phi$ and a discrete realization of the regular starting weights.
Its vectors use the doubled coordinates above. `Separated` with bound
$B$ requires each positive coordinate and each absolute difference of
distinct plane coordinates to exceed $2B$, including differences across
the two factors. This puts Arthur (6.1.4) and (6.3.5) in the same units.
The starting bound is zero. The prescribed bound applies at all auxiliary
places after multiplication by the same $n$.

## The prescription in one field

`Setting` supplies `GlobalGL.CuspidalData` with component maps at all
infinite and finite places. Here duality is ordinary contragredience.
`Lift` chooses the square class representative $\delta\in K^\times$,
quadratic idèle class characters $\eta_i$ (quadraticity is required in
`Prescribed`), a row of cuspidal labels, a finite exceptional set and
real identifications. The determinant of each symplectic row is trivial.
`Lift.eta` is $\prod_i\eta_i$, required to be nontrivial when $N_O=2$.
`Lift.sum` has one block per row, with Arthur $\mathrm{SL}_2$ dimension
one. `Generic`, degree $N$ and `Elliptic` require a generic sum of
distinct individually self-dual blocks. Each $N_i<N$ is recorded in
`Prescribed.smaller`.

This reads the global parameter in AGIKMS p. 198 (printed there with
superscript $\mathrm{sim}$) by Arthur's construction (6.3.2) in the
discrete composite case. A simple datum has just one side of the standard
decomposition. Simplicity of a global parameter in Arthur §1.4 refers
to a single simple summand. The two positive standard dimensions here
require a sum with simple constituents. Requiring a single global
cuspidal label for the whole datum would lose the decomposition.

The following predicates are **supplied inputs**. Their intended
interpretations must be established independently in an application.

* `realizes` must realize each label by a unitary cuspidal automorphic
  representation with the entire indicated system of local components.
  `simpleImage` must give its simple endoscopic type and determinant.
* `productImage` must place the global sum in the specified elliptic
  datum, including agreement of $\delta$ and $\eta$ in the discriminant
  case and the specified embedding in odd dimension. `finiteImage` tests
  the localized sum with the same data at every finite place.
  `RealData.inImage` tests the common real datum under the chosen
  identifications.
* `realizesTests` must identify the central tests and finite contributions
  with those for the actual simple constituents. `RealData.centre` must
  compute the character on the chosen product centre `Z` for discrete
  classes in the image.

The Lean predicates are parameters of the reduction. In particular
`GlobalGL.localize` maps the blocks by the supplied component maps.
Formal facts about localization and tensor realization alone give none
of these automorphic or endoscopic identifications.

### The clauses of Arthur Proposition 6.3.1

**(i)** Only specialization of the field, marked group and parameter
at the distinguished place is used. `realChart` identifies each real
completion with $\mathbb R$. `RealIdentification` supplies group
isomorphisms at **every** infinite place. `SplitChart` acts entrywise.
`EvenChart` conjugates after scalar transport by a diagonal matrix which
scales the trace-zero coordinate of the binary plane by $a$, where
$a^2 e=\delta_v$ and $e=\pm1$ represents the real sign. This implements
the change of variables in the form of `EvenOrthogonal`.
`RealDeterminants` tests the actual restrictions of the $\eta_i$.
`Prescribed.specializes` gives equality of the real localization with
$\phi$ and `components` gives the ordered models there. There is no
Levi specialization or isomorphism of component groups in this statement.

**(ii)** Since the distinguished place is real, `FiniteCondition`
applies at every finite place $v$. It exhibits continuous quasicharacters
$\chi_{ij}$ of $K_v^\times$ and representatives of the actual component
classes with diagonal entries $\chi_{ij}(\operatorname{artin}_v(w))$
for all $(w,d)$ in the Weil–Deligne source. Thus the Deligne
$\mathrm{SL}_2$ acts trivially. The product over $j$ is $\eta_{i,v}$.
`Setting.geometric` requires geometric Weil reciprocity and `artin`
inverts its abelian coordinate `reciprocityUnits`, so arithmetic
Frobenius corresponds to a uniformizer as in AGIKMS §1.1.
`Unramified` tests triviality on the units of the completed integer ring.
At most one **occurrence** $(i,j)$ may ramify at a given $v$.
This counts the subparameter with each distinct constituent taken once,
as in (ii). Here all multiplicities are one. Outside `Lift.exceptional`
every character is unramified. The finite set may vary with the lift.

**(iii)** The first part of (iii)(a) supplies the description of discrete
constituents in relative general position retained in (♭).
`Prescribed.auxiliary` imposes the models and discreteness at every
other real place, with separation supplied by `Admissible`. There is
no packet surjectivity requirement, no (iii)(b) or (iii)(c), and no
assignment of separate auxiliary places to the odd rows as in (6.3.6).
The prescribed degrees and simultaneous scale are additional conditions
inspired by AGIKMS. Proposition 6.3.1 by itself does not state them.

## Central characters and admissibility

There are two different central prescriptions. On the product,
`Admissible` requires a discrete *local* witness at the scaled weights
with character `Problem.auxiliaryCharacter` on `D.Z`. Each actual auxiliary
component must have that character. The specialization to character one
is the triviality condition of (♭) on the centre being tested. It requires
a choice of centre and a character map descending to the indicated classes.
For example, inversion on compact $\mathrm{SO}(2)$ fixes $\{\pm1\}$
but inverts general torus characters. Testing this subgroup alone gives
no conclusion of triviality on the full torus. A prescription involving
oriented torus characters needs that extra choice and a check of its
compatibility with the class convention.

In the construction of the **simple constituents**, Arthur §6.2,
pp. 310–311 and Remark 2 on p. 319, requires the product of central
characters to be trivial on a diagonal group. For the orthogonal plane
this is the finite subgroup of rational points of the torus cut out by
the compact at finite places. The other constituent groups here are
$\mathrm{SO}(3)$ and $\mathrm{Sp}(0)$ with trivial centre.
`CentralTests` uses the image of each finite test group in a tuple of
circles, allowing an orientation at each real place. It requires the
diagonal $-1$ for each orthogonal plane and the trivial subgroup otherwise.
In the circle coordinate the plane of weight $k$ has exponent $k/2$,
since $z/\bar z=(z/|z|)^2$. For every test tuple $z$ of row $i$,
`Balanced` requires

$$
c_i(z)\,z_u^{k_{i,u}/2}\prod_{v\ne u,\ v\mid\infty}
 z_v^{n k_{i,\mathrm{base}}/2}=1 .
$$

The natural-number divisions in Lean are exact for these planes and
irrelevant on trivial groups. `CentralTests.Spherical` means that
the finite contribution $c_i$ is one. Allowing a specified finite
contribution generalizes this test. Any such correction needs its own
realization compatible with the finite-place bound.

These constraints explain the explicit common-scale hypothesis. Odd
symplectic weights must remain odd. Moreover, for an orthogonal plane
in the spherical case the test at $-1$ requires
$k_{i,u}/2+(d-1)n k_{i,\mathrm{base}}/2$ even. In the other field the
coefficient $d-1$ becomes $d$. Subtraction forces the scaled auxiliary
exponent even and then the initial exponent even. Thus even arbitrarily
large scales cannot resolve every central obstruction. The hypothesis
`CommonScales` isolates the compatibility needed for this particular
prescription. No claim is made that it holds for arbitrary markings,
tests or fields.

## Checked steps and scope

`card_away` computes the size of the subtype of actual infinite places
other than the distinguished place. Lean subtracts the singleton from
the full finite set, uses the vanishing of the number of complex places
and identifies the number of real places with the degree. The first
example specializes this to `LocalFormFamily` with arbitrary retained
finite sets in the two fields. Substitution and natural-number arithmetic
give the consecutive counts $d-1,d$ needed by
`Langlands.Endoscopy.Real.consecutiveLocalFormProducts`. The second
example applies `CommonScales` to the maximum of two eventual cutoffs
and obtains both prescriptions at one positive scale with trivial
auxiliary character, before identifying the classes.

For application, fix the pinned Whittaker data and compatible measures
throughout the comparisons. The statement itself contains no transfer or
measure identity. The single-field constructions, realization and image
criteria, central compatibility and parameter identification must be
available independently of the degree $N$ real tempered identity and of
the assertion that its product scalar equals one. In particular one
cannot use Arthur Lemma 6.6.3, Mok Proposition 7.7.1 or consequences of
these inputs through stabilization, packet classification, multiplicity
formulae or choices of normalization. Induction on simple rows must use
the strict inequalities in `Prescribed`. The CM construction, exclusions
for a restricted trace argument, global distribution comparison and
finite-place cancellation are outside this reduction.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
  relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3, §§1.1–1.2, pp. 16–17 and Appendix E.3,
  pp. 197–199, especially (♭) on p. 198.
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Arthur, *The Endoscopic Classification of Representations. Orthogonal
  and Symplectic Groups* (2013), §1.2, pp. 10–12 and §1.4,
  pp. 27, 29, 33–34, 38, especially (1.4.1), (1.4.7), (1.4.12).
  See also §6.1, pp. 303–304, §6.2, pp. 309–312, 317–319
  (Corollary 6.2.4 and Remark 2) and §6.3, pp. 319–324
  (Proposition 6.3.1, (6.3.2), (6.3.5), (6.3.6)).
  `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
