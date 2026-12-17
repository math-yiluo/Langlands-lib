# At most three distinct characters of square one

`Langlands.Endoscopy.Real.arthurCharacterBound.{u}` proves
`ArthurCharacterBoundStatement.{u}` from [ArthurFinitePlace](ArthurFinitePlace.md).
Let $s$ be a sparse multiset of quasicharacters of a nonarchimedean local
field $K$ of characteristic zero. Suppose the $N$ characters $\chi_i$ are
distinct, each belongs to $s$, and $\chi_i(x)^2=1$ for every $x\in K^\times$.
The bound $N\le 3$ concerns this family. The multiset may contain other
unramified characters and repetitions.

## Evaluation on a generator

The private lemma `exists_unramified_eval` uses the multiplicative valuation
$v$ on $K^\times$. By cyclicity of the nonzero value group, choose a generator
$g$. Surjectivity of `ValuativeRel.valuation` gives a lift $\pi\in K^\times$
with $v(\pi)=g$. Either a uniformizer or its inverse works.

For each $x\in K^\times$, write $v(x)=g^n$ with $n\in\mathbb Z$. Then
$v(x/\pi^n)=1$. By the definition of `ArthurPlace.Ramified`, an unramified
quasicharacter $\eta$ takes the value one on this quotient, so
$\eta(x)=\eta(\pi)^n$. Thus equality on $\pi$ implies equality on all of
$K^\times$.

## Counting indices

The proof partitions `Fin N` according to `Ramified (χ i)` and uses
`Finset.card_le_card_of_injOn` twice.

* Each ramified index maps by $i\mapsto\chi_i$ into the finite set underlying
  `s.filter Ramified`. This map is injective by hypothesis. Removing duplicates
  can only decrease the cardinality, and `ArthurPlace.Sparse` bounds the
  number of ramified occurrences by one.
* On the complementary indices, $i\mapsto\chi_i(\pi)$ is injective by the
  evaluation lemma and distinctness of the family. Its values, viewed in
  $\mathbb C$, lie in $\{1,-1\}$ by `sq_eq_one_iff`. This gives at most two
  indices, including when the residue characteristic of $K$ is two.

Adding the two bounds gives $N\le 1+2=3$.

## Role in the finite-place argument

Arthur's Proposition 6.3.1(ii) supplies the sparsity condition on the
subparameter. The proof above isolates the numerical bound $N<4$ in the
finite-place paragraph of the proof of Lemma 6.6.3. The deduction of
distinctness and square one from a finite centralizer and the cancellation
of finite-place terms in a global comparison lie outside this counting result.

* J. Arthur, *The Endoscopic Classification of Representations. Orthogonal
  and Symplectic Groups* (2013), pp. 321 and 358,
  `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
  Appendix E.3, proof of Lemma E.3.1, pp. 198–199, for the use of condition
  (ii) to cancel the finite-place terms, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
