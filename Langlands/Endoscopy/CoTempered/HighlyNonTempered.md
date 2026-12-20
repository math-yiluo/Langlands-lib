# Highly non-tempered summands

The module `Langlands.Endoscopy.CoTempered.HighlyNonTempered` formalizes
Definition 6.4.1 of AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.4, pp. 109–110). It states Lemma 6.4.2 as the
implication `HighlyNonTemperedExistenceStatement`. The implication starts from
inputs named after the results that the source's proof cites. The source
remarks that the lemma is a special case of [T2, Proposition 1.3]. This file
states the lemma and does not prove it.

## Setting of the source

Let $P=MN_P$ be a standard maximal parabolic subgroup of $G$ with
$M\cong \mathrm{GL}_k(E)\times G_0$. Let $\psi_M=\psi_{\rm GL}\oplus\psi_0$
with $\psi_{\rm GL}=\rho\boxtimes S_{2\alpha+1}\boxtimes S_{2\beta+1}$
irreducible and conjugate-self-dual. Write $a=2\alpha+1$ and $b=2\beta+1$,
and let $\pi_M=\pi_{\rm GL}\boxtimes\pi_0\in\Pi_{\psi_M}$. By the Langlands
classification $\pi_0$ is the unique irreducible quotient of its standard
module $I(\mathfrak m_0)\rtimes\tau_0$. Here every segment of
$\mathfrak m_0$ has positive midpoint and $\tau_0$ is irreducible tempered.

## Segments and multisegments

`HalfSegment Λ` records a segment $[x,y]_\rho$ with $x,y\in\frac12\mathbb Z$
and $y-x\in\mathbb Z_{\ge0}$. It stores the label `ρ : Λ` of the unitary
supercuspidal $\rho$, the doubled midpoint `mid` $=x+y\in\mathbb Z$ and the
length `len` $=y-x+1\in\mathbb Z_{>0}$. Thus $x=(\mathrm{mid}-\mathrm{len}+1)/2$ and
$y=(\mathrm{mid}+\mathrm{len}-1)/2$, and the midpoint of the source is
`mid / 2`. `HalfMultisegment Λ` is the type of multisets of segments, and
`Positive m` says that every segment of `m` has positive midpoint.

- `HalfSegment.translate ρ a b j` is $[-\alpha+c,\alpha+c]_\rho$ with
  $c=\beta-j$: doubled midpoint $b-1-2j$ and length $a$.
- `HalfSegment.central ρ a` is $[-\alpha,\alpha]_\rho$.
- `HalfSegment.kappaTwice b` is $2\kappa$, where $\kappa\in\{1,\tfrac12\}$
  and $\beta-\kappa\in\mathbb Z$. So $\kappa=\tfrac12$ exactly when $b$ is
  even, and $\kappa=1$ exactly when $b$ is odd.
- `HalfSegment.lt_half_iff_kappa_le` proves that $c=\beta-j\ge\kappa$ if and
  only if $j<\lfloor b/2\rfloor$.
- `HalfMultisegment.gl ρ a b` is
  $\mathfrak m_{\rm GL}=\sum_{c=\beta,\beta-1,\dots,-\beta}[-\alpha+c,\alpha+c]_\rho$.
  This is the sum over $j<b$.
- `HalfMultisegment.doubled ρ a b` is
  $2[-\alpha+\beta,\alpha+\beta]_\rho+\dots+2[-\alpha+\kappa,\alpha+\kappa]_\rho$.
  This is twice the sum over $j<\lfloor b/2\rfloor$.
- `HalfMultisegment.hnt m₀ ρ a b` is
  $\mathfrak m=\mathfrak m_0+$`doubled ρ a b`, the multisegment of Definition 6.4.1.
- `positive_doubled` and `Positive.hnt` prove that the doubled translates
  have positive midpoints. Hence $\mathfrak m$ has positive midpoints
  whenever $\mathfrak m_0$ does.

## Standard modules on the groups

The groups are local groups `LocalGroup` without further structure, so the
parabolic inductions are given by a structure `StandardModules Λ`:

- `linear d` is the group $\mathrm{GL}_d(E)$, and `deg ρ` is the degree of $\rho$.
- `dual ρ` is the label of ${}^c\rho^\vee$.
- `delta s` is the essentially discrete series $\Delta([x,y]_\rho)$ of
  $\mathrm{GL}_{\deg\rho\cdot(y-x+1)}(E)$.
- `IsStandard seg M` says that the parabolic model `M` of a group `H` is the
  standard parabolic subgroup whose Levi subgroup is
  $\mathrm{GL}_{d_1}(E)\times\dots\times\mathrm{GL}_{d_t}(E)\times K$, in this
  order, for the segments `seg : Fin t → HalfSegment Λ`. Parabolic models are
  the `Classification.ParabolicModel` used by the actual maximal inductions
  of a packet table.

`Induced H K m` is an enumeration of the multisegment `m` together with such
a standard parabolic subgroup of `H`. `Induced.ind L σ` is then the
normalized parabolic induction
$\Delta(s_1)\times\dots\times\Delta(s_t)\rtimes\sigma$ of the external tensor
product $\Delta(s_1)\boxtimes\dots\boxtimes\Delta(s_t)\boxtimes\sigma$. Its
construction is the one used for `PacketTable.GeneralLinear.inducing`.

- `HasHead V π` says that $\pi$ is the unique irreducible quotient of the
  representation `V`. It asks for a surjection onto $\pi$ whose kernel is the
  kernel of every surjection onto an irreducible smooth representation.
- `IsStandardModule π m τ` says that $I(\mathfrak m)\rtimes\tau$ is the
  standard module of $\pi$. The segments of $\mathfrak m$ have positive
  midpoints, $\tau$ is tempered, and $\pi$ is the unique irreducible quotient
  of the induction for some enumeration of $\mathfrak m$ by non-increasing
  midpoints. Grouping segments of equal midpoint, this induction is
  $\tau_1|\cdot|_E^{s_1}\times\dots\times\tau_r|\cdot|_E^{s_r}\rtimes\tau$
  with $s_1>\dots>s_r>0$.
- `opposite m` replaces each $[x,y]_\rho$ by $[-y,-x]_{{}^c\rho^\vee}$.
- `Embeds π m τ` says that
  $\pi\hookrightarrow{}^c\tau_1^\vee|\cdot|_E^{-s_1}\times\dots\times{}^c\tau_r^\vee|\cdot|_E^{-s_r}\rtimes\tau$.
  It asks for an injective intertwining map into the induction of `opposite m`,
  enumerated by non-decreasing midpoints.

## Definition 6.4.1

`HNTTempered ρ a b τ₀ τ` describes the tempered representations allowed in
the definition. The representation $\tau$ is tempered. If $b$ is even
($\kappa=\tfrac12$), then $\tau=\tau_0$: the pairs (group, class) are equal.
If $b$ is odd ($\kappa=1$), then
$\tau\hookrightarrow\Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$ by an
injective intertwining map into an actual induction.

`IsHighlyNonTempered π ρ a b m₀ τ₀` is Definition 6.4.1 for
$\psi_{\rm GL}=\rho\boxtimes S_a\boxtimes S_b$ and the standard module
$I(\mathfrak m_0)\rtimes\tau_0$ of $\pi_0$. It holds when some $\tau$
allowed by `HNTTempered` makes $I(\mathfrak m)\rtimes\tau$ the standard
module of $\pi$, with $\mathfrak m=\mathfrak m_0+2[-\alpha+\beta,\alpha+\beta]_\rho+\dots+2[-\alpha+\kappa,\alpha+\kappa]_\rho$.
The group of $\tau$ is part of the existential.

## Lemma 6.4.2

The actual maximal induction is that of a packet table: `R.ind p c` for an
operator system `R : D.Operators` and a presentation `p` with one GL block
(`p.t = 1`). It is induced from $\pi_{\rm GL}\boxtimes\pi_0$, where $\pi_0$
is a residual class `c`. Induction data `N : p.Counts` with a splitting
`R.Splitting p N` realize the irreducible summands
$s\in$ `N.Summand c.val` as actual direct summands, with classes
`N.label c.val s`.

`ExistenceInputs N S ρ a b` collects the source inputs for all residual
classes:

- `ag` is [AG, Lemma 2.2] on $G$. If $\mathfrak m$ has positive midpoints,
  $\tau$ is tempered and
  $\pi\hookrightarrow{}^c\tau_1^\vee|\cdot|^{-s_1}\times\dots\rtimes\tau$,
  then $I(\mathfrak m)\rtimes\tau$ is the standard module of $\pi$.
- `sub` is the converse part of the Langlands classification. The Langlands
  quotient of $I(\mathfrak m)\rtimes\tau$ embeds in
  ${}^c\tau_1^\vee|\cdot|^{-s_1}\times\dots\rtimes\tau$.
- `tadic` holds for the standard module $I(\mathfrak m_0)\rtimes\tau_0$ of
  a residual class and every tempered $\tau$. At most one summand of
  $I_P(\pi_M)$ embeds in
  ${}^c\tau_1^\vee|\cdot|^{-s_1}\times\dots\rtimes\tau$ (for
  $\mathfrak m$ as above), and one does when $\tau$ is allowed. In the
  source this comes from Tadić's formula (as stated in the paper's appendix,
  after [T, Theorems 5.4, 6.5] and [Ban, Theorem 7.3]), which shows that
  ${}^c\tau_1^\vee|\cdot|^{-s_1}\otimes\dots\otimes\tau$ occurs in
  $\mathrm{Jac}_{P'}(I_P(\pi_M))$ with multiplicity at most one, and at
  least once for the allowed $\tau$. The rest of the derivation uses
  exactness of Jacquet modules on $I_P(\pi_M)=\bigoplus_s s$
  (semisimplicity of the unitary induction), the central character argument
  and Frobenius reciprocity.
- `central` applies when $b$ is odd. The tempered induction
  $\Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$ has a tempered irreducible
  subrepresentation, and at most two of them up to equality of (group,
  class). This is the count "$1$ or $2$ according to $\kappa=\tfrac12$ or
  $\kappa=1$" at the end of the source's proof. The group of $\tau$ is any
  group carrying a parabolic model that `IsStandard` designates as the
  standard parabolic subgroup with Levi
  $\mathrm{GL}_{a\deg\rho}(E)\times K_0$; the bound is meant for a structure
  `S` that designates one such group, as the source fixes the classical
  group $G_0'$ of this Levi.

`HighlyNonTemperedExistenceStatement` says the following. Fix a presentation
`p` with `p.t = 1`, a splitting, the inputs, an inducing occurrence `j` of
the residual packet, and a standard module $I(\mathfrak m_0)\rtimes\tau_0$
of its class $\pi_0$. Then:

1. some summand `s : N.Summand ((B.packet p.residual).label j)` is highly
   non-tempered. It is marked over the original occurrence `j` as the
   occurrence `⟨j, s⟩ : N.Occ`, and it comes with intertwining maps
   $\iota:\pi\to I_P(\pi_M)$ and $\kappa:I_P(\pi_M)\to\pi$ with
   $\kappa\circ\iota=\mathrm{id}$;
2. if $b$ is even ($\kappa=\tfrac12$), there is only one highly
   non-tempered summand;
3. there are at most two highly non-tempered summands. Summands are counted
   as elements of `N.Summand`, that is, with multiplicity, and the count is
   `Set.encard`.

The source's proof deduces existence from `tadic` for an allowed $\tau$:
$\tau_0$ itself when $b$ is even, and one supplied by `central` when $b$ is
odd. The resulting embedding gives the standard module by `ag`, using the
positivity of $\mathfrak m$. For the count, `sub` sends each highly
non-tempered summand to its allowed $\tau$. By the uniqueness part of `tadic`
this map is injective, so there are at most as many summands as allowed
$\tau$.
