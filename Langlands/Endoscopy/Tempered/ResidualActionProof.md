# The determinant permutation on residual packet occurrences: proof

`Langlands.Endoscopy.Tempered.residualAction` proves
[`ResidualActionStatement`](ResidualActionStatement.md) in all nine of its
universe parameters `u v w i g r o j b`, for the type exactly as stated there.
The sources and the meaning of the hypotheses are on the statement page. This
page describes the Lean proof.

The module first proves `residualAction_of_spectrum`, which derives
`ResidualActionStatement` from
[`ResidualSpectrumStatement`](ResidualSpectrumStatement.md) at the same
universes. `residualAction` applies it to `residualSpectrum`, the proof of
`ResidualSpectrumStatement` in `Langlands.Endoscopy.Tempered.ResidualSpectrumProof`.

## Notation

Fix the key $x$ of the statement. Write $P$ for the parameter `B.P x`,
$R$ for the packet `B.packet x` with occurrences $a$, labels $\lambda(a)$ and
characters $\langle a,\cdot\rangle$ of the full component quotient
$\mathcal S$ = `P.family.Full`, and $\pi_a$ for `packetRep B x a`. Write
$p : A \to \mathcal S$ for the quotient map `P.family.centralRelations.mkQ`
and $\det : A \to \mathbf Z/2$ for `P.family.det`. For the connected labels
$L$ write $q : L.B \to \mathcal S$, $\rho$ for the map from occurrences to
$J$ and $\eta_j$ for the connected characters, so that
$\langle a, q(y)\rangle = \eta_{\rho(a)}(y)$ (`L.pairing`).

## Step 1: the full spectrum

`ResidualSpectrumStatement` at the key $x$, with the regularity hypothesis,
gives the first two conclusions (`B.Independent x` and
`B.S.ComponentTests (B.P x).group`) and, for the given character $\chi$, a
`DetTwist` $d$ with
$$
\mathrm{model}(d(c)) \simeq \chi\otimes\mathrm{model}(c)
$$
for every admissible irreducible class $c$ of the full group.

## Step 2: labels from equivalences

The private lemma `irr_eq_of_equiv` shows that two admissible irreducible
classes $c, c'$ coincide as soon as their chosen models are equivalent. The
model of $c$ is the representative chosen by
`SmoothRep.IrreducibleIsoClass.exists_eq`, whose class is $c$; so
`SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv` identifies the
underlying isomorphism classes, and the admissibility component of the
subtype is a proposition.

Composing with the equivalence of Step 1 gives the step `htw` used twice
below: if $\pi_c \simeq \chi\otimes\pi_a$ then $\lambda(c) = d(\lambda(a))$.

## Step 3: the permutation and its weight

The determinant descends to `P.family.evenDet hz` on $\mathcal S$ because
$\det z = 0$. Let $\varepsilon = (-1)^{\det}$ be the character
`parityCharacter.compAddMonoidHom (P.family.evenDet hz).toAddMonoidHom`, so
that $\varepsilon(p(s)) = (-1)^{\det s}$ by definition, and
$\varepsilon^2 = 1$ since $t + t = 0$ in $\mathbf Z/2$.

By `B.PairingBijection x` the map $a\mapsto\langle a,\cdot\rangle$ is a
bijection from occurrences onto all characters of $\mathcal S$. Define
$\sigma(a)$ as the occurrence whose character is $\varepsilon\cdot\langle
a,\cdot\rangle$ (`Equiv.ofBijective`). Then
$$
\langle\sigma(a), p(s)\rangle = (-1)^{\det s}\,\langle a, p(s)\rangle,
$$
which is the field `weight` of `PacketAction`, and $\sigma$ is an involution
because $\varepsilon^2 = 1$ and the pairing is injective. The permutation is
`Function.Involutive.toPerm σ`.

## Step 4: the connected label is preserved

For $y \in L.B$ the presentation `L.presents` gives a sign $s$ with
$p(s) = q(y)$ that is connected. On the even orthogonal row this means
$s \in A^+$, so $\det s = 0$ and $\varepsilon(q(y)) = 1$. Hence
$$
\eta_{\rho(\sigma a)}(y) = \langle\sigma(a), q(y)\rangle
= \varepsilon(q(y))\,\langle a, q(y)\rangle = \eta_{\rho(a)}(y)
$$
for all $y$, and injectivity of $\eta$ gives $\rho(\sigma a) = \rho(a)$.

## Step 5: trivial determinant

Suppose every $s$ lies in $A^+$. Every element of $\mathcal S$ is some
$p(s)$, and such an $s$ is a connected sign, so `L.presents` makes $q$
surjective. Then $\rho$ is injective: if $\rho(c) = \rho(a)$, the characters
of $c$ and $a$ agree on the image of $q$, hence everywhere, and the pairing is
injective.

Given $a$, the stability hypothesis supplies $c$ with
$\pi_c \simeq \chi\otimes\pi_a$. The fiber hypothesis gives
$\rho(c) = \rho(a)$, so $c = a$ and $\pi_a \simeq \chi\otimes\pi_a$. In
particular the self-twist criterion holds in this case.

Moreover $\varepsilon = 1$, since every element is $p(s)$ with
$\det s = 0$, so $\sigma(a) = a$. Step 2 applied to
$\pi_a\simeq\chi\otimes\pi_a$ gives $\lambda(\sigma a) = \lambda(a) =
d(\lambda(a))$, the field `label` of `PacketAction`.

## Step 6: nontrivial determinant

Suppose $s_0 \notin A^+$, so $\varepsilon(p(s_0)) = -1$. Then $\sigma$ has
no fixed point: $\sigma(a) = a$ would give
$\varepsilon\cdot\langle a,\cdot\rangle = \langle a,\cdot\rangle$, hence
$\varepsilon = 1$ in the group of characters, and $-1 = 1$ in $\mathbf C$.

By Step 4 and the fiber hypothesis at $a$ and $\sigma(a)$, either
$\sigma(a) = a$ or $\pi_{\sigma a} \simeq \chi\otimes\pi_a$. The first is
excluded, so Step 2 gives $\lambda(\sigma a) = d(\lambda(a))$.

For the self-twist criterion, the implication from $A^+ = A$ fails at $s_0$,
so it holds vacuously. Conversely, if $\pi_a \simeq \chi\otimes\pi_a$, Step 2
gives $\lambda(a) = d(\lambda(a)) = \lambda(\sigma a)$. Multiplicity freedom
then forces $\sigma(a) = a$, a contradiction. So no member is isomorphic to
its twist, matching the failure of $A^+ = A$.

## Hypotheses used

The even orthogonal kind is used only to read a connected sign as an element
of $A^+$, and $\det z = 0$ only to define `evenDet`. Regularity of the Haar
measure enters only through `ResidualSpectrumStatement`. Stability under the
twist is used only for trivial determinant, and multiplicity freedom only for
the self-twist criterion with nontrivial determinant. The injectivity of $q$
in `L.presents` is not used.
