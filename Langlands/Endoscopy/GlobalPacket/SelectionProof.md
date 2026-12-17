# Selection tested on the block generators

`Langlands.Endoscopy.GlobalPacket.selectionTest` proves
`SelectionTestStatement` from [Selection](Selection.md) at all its universe
levels. For every restricted occurrence $\pi$ and every family of GL signs
$h$ it gives

* `selected_iff_rowTest`: `Selected D π h ↔ RowTest D π 0`, and
* `selectedEven_iff_rowTest`: when $\det z_\psi=0$,
  `SelectedEven D π h hz ↔ ∃ a, RowTest D π a`.

These are the generator forms of the comparison of the global component
character with the canonical sign character in Arthur §1.5 (1.5.3)–(1.5.5)
and Mok §2.5 (2.5.1)–(2.5.8), as described in [Selection](Selection.md).
The argument below is linear algebra over $\mathbf F_2$ on the common
presentation of [Occurrence](../Packet/Occurrence.md).

## The discrepancy functional

Write $k=\mathbf F_2$, $\iota$ for the block index `s.Index`, $e_i$ for the
basis vectors of $A=k^\iota$ and $q\colon A\to\mathcal A$ for the quotient
map onto `s.family.Full`. Let $\chi$ be the global pairing
`Localization.pairing D π` and $\varepsilon$ the root-number character
`h.epsilon`. Both are complex characters of a $k$-vector space, so their
values are $\pm1$. The functional `characterParity` from
[ComponentDescent](../Packet/ComponentDescent.md) records the negative values
of each as a $k$-linear map $c_\chi, c_\varepsilon\colon\mathcal A\to k$ with
$(-1)^{c_\chi(y)}=\chi(y)$, by `characterParity_spec`. The private
functional

$$
\delta=(c_\chi-c_\varepsilon)\circ q\colon A\to k
$$

measures where the two characters differ. Since $b\mapsto(-1)^b$ is
injective on $k$, this gives two translations.

* $\chi(q(x))=\varepsilon(q(x))$ if and only if $\delta(x)=0$.
* $\chi(q(e_i))=(-1)^b\,\varepsilon(q(e_i))$ if and only if
  $\delta(e_i)=b$, using $(-1)^{b}(-1)^{c}=(-1)^{b+c}$.

The determinant of the block family satisfies
$\det(e_i)=N_i \bmod 2$, where $N_i$ is the degree of the block $i$,
because the dimension of the occurrence $i$ in `Blocks.family` is that
degree.

## Translating the tests

By `rowTest_iff` in [Selection](Selection.md), `RowTest D π a` says that
$\chi(q(e_i))=(-1)^{aN_i}\varepsilon(q(e_i))$ for every block $i$. By the
second translation and the determinant value this is the condition
$\delta(e_i)=a\det(e_i)$ for all $i$, that is, $\delta=a\cdot\det$ on the
basis.

By `selected_iff` and `test_iff`, `Selected D π h` says that
$\chi(q(x))=\varepsilon(q(x))$ for every $x\in A$, which by the first
translation is $\delta=0$. By `selectedEven_iff` and `test_iff`,
`SelectedEven D π h hz` says the same for every $x$ in $A^+=\ker\det$, that
is, $\delta$ vanishes on $\ker\det$.

Every $x\in A$ equals $\sum_i x_i e_i$, so a $k$-linear functional $L$ on
$A$ satisfies $L(x)=\sum_i x_iL(e_i)$ (the private lemma `expand`).

## The common quotient

If $\delta=0$, then in particular $\delta(e_i)=0=0\cdot\det(e_i)$. Conversely,
if $\delta(e_i)=0$ for every $i$, the expansion gives $\delta=0$. Hence
selection on the common quotient is `RowTest` at $a=0$.

## The connected even orthogonal quotient

If $\delta(e_i)=a\det(e_i)$ for all $i$, the expansion of both $\delta$ and
$\det$ gives

$$
\delta(x)=\sum_i x_i\,a\det(e_i)=a\det(x),
$$

which vanishes on $\ker\det$.

Conversely, suppose $\delta$ vanishes on $\ker\det$. A linear functional
vanishing on the kernel of $\det$ is a multiple of $\det$, and the proof
treats the two cases of $\det$ separately.

* If $\det(y)=1$ for some $y\in A$, put $a=\delta(y)$. For every $i$ the
  vector $e_i-\det(e_i)\,y$ lies in $\ker\det$, so
  $\delta(e_i)=\det(e_i)\,\delta(y)=a\det(e_i)$.
* Otherwise $\det$ is identically zero, since $k$ has only the values $0$
  and $1$. Then every $e_i$ lies in $\ker\det$, so $\delta(e_i)=0$, and
  $a=0$ works. This is the case where all degrees $N_i$ are even, and then
  every $a$ works.

Hence selection on the connected even orthogonal quotient is `RowTest` for
some single $a$, used in every row. The hypothesis $\det z_\psi=0$ enters only
through the definition of `SelectedEven`.

## Scope

The proof uses only the representative identities `test_iff`,
`selected_iff`, `selectedEven_iff` and `rowTest_iff` of
[Selection](Selection.md), together with `characterParity`. It does not use
the paired remainder identities, the localization squares or any property of
the pair factors beyond the hypotheses that define `h.epsilon`.
