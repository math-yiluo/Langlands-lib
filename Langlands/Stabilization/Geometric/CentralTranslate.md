# Separating central translates

`Langlands.Stabilization.Geometric.CentralTranslateStatement` is an algebraic
criterion for recovering coefficients in the sums over central translates in
James Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2 pp. 15–18 and §9 pp. 129–131.
Arthur takes $V=S$ in (9.3) and (9.4) and uses independence of distributions
on two different test spaces. The criterion here gives sufficient conditions
for this step when the set of translates may be infinite.

## Statement

Let $E$ be a complex vector space and $A$ a unital complex subalgebra of
$\operatorname{End}(E)$. For each $z\in Z$ take linear forms
$D_{z,j}$ on $E$, indexed by $j\in J$, and a finitely supported coefficient
function $c_z$ on $J$. Write $B_z=\operatorname{supp}(c_z)$.
There are two assumptions.

* For each $f\in E$, only finitely many $z$ have
  $D_{z,j}(Tf)\ne 0$ for some $T\in A$ and some $j\in B_z$.
  The finite bound may depend on $f$. It must work for all $T$ at once.
* For each distinct $z,y$ there are $T$ in the centre of $A$, distinct complex numbers $a,b$
  and natural numbers $m,n$ such that
  $D_{z,j}\circ(T-aI)^m=0$ for $j\in B_z$ and
  $D_{y,j}\circ(T-bI)^n=0$ for $j\in B_y$.

For each $z$ and $f$ there is a single operator in $A$ taking $f$ to a test
with the same $D_{z,j}$ values for $j\in B_z$ and zero $D_{y,j}$ values for
every $y\ne z$ and $j\in B_y$. Furthermore, if $(D_{z,j})_{j\in J}$ is
linearly independent for each $z$, then
$$
 \left(\forall f\in E,\quad
 \sum_{z\in Z}\sum_{j\in B_z}c_z(j)D_{z,j}(f)=0\right)
 \quad\Longrightarrow\quad c=0,
$$
with no finiteness assumption on $Z$ or $J$.
The inner form is `Finsupp.linearCombination`. The outer `finsum` is a
genuine finite sum at each test by the first assumption with $T=I$.

The algebraic reason for the criterion is that the powers of $X-a$ and
$X-b$ are coprime. A polynomial in the indicated operator can thus preserve
one family of values and kill the other. For each of the finitely many
other translates that can contribute on $Af$, choose such a polynomial
operator. Centrality lets any one of these factors act last, so their
product kills all those translates simultaneously.

## Scope of the application

In III §2 the translation index is the image of the rational centre bounded
outside $V$ modulo the central data. It is this image that plays the role
of the index type $Z$ here. For (9.3) one would use admissible tests and
the extended unipotent basis. For (9.4) one would restrict to admissible
unstable tests and the indices outside the ordinary stable basis.
In these applications the coefficient function is the same at each
translate. The algebraic formulation permits variation in $z$.

Multiplication by invariant functions suggests a choice of $A$. For
example, the trace on $SL_2$ has values $2$ and $-2$ on the two central
translates of the unipotent set. Powers in the second assumption allow
for derivatives, which occur in the general space of distributions at
archimedean places. See Arthur, *A stable trace formula I. General
expansions* (`arthur-stable-trace-formula-I`), §1 pp. 16–18.
The criterion leaves the actual construction of multipliers, preservation
of the two test spaces, support bounds and independence on each of those
spaces to the application.
