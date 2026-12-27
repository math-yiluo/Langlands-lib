# From rational kernels to a local coefficient

`TorusLocalProportionalityStatement` isolates the density argument of
Arthur, *A stable trace formula III*, §7, Lemma 7.3, pp. 110–111, including
the smoothness assertion in (7.11) at a finite place.

Let $E/F$ be Galois between number fields and let $T$ be an affine
commutative group scheme over $F$ split as a torus over $E$. Take a
finite place $v$ and an auxiliary finite place $a$, each having a unique
place above it in $E$, with the two places above distinct. On
$X=T(F_v)$ use the affine point topology. A finite family of characters
over $E$ cuts out $A\subset X$ by the inequalities $\chi_j(x)\ne 1$
over the completion of $E$. Use the same inequalities over $E$ for
rational points $y\in T(F)$ and write $d y$ for localization at $v$.

Let $L_x$ and $B_x$ be complex linear forms on one test space $M$, with
$L_x(f)$ and $B_x(f)$ locally constant on $A$ for each fixed $f$. Suppose
$\ker L_{d y}\subseteq\ker B_{d y}$ for every regular rational $y$.

1. If every $L_x$ on $A$ takes a nonzero value, then there exists a locally
   constant $e:A\to\mathbb C$ with $B_x(f)=e(x)L_x(f)$ for all $x\in A$
   and all $f$.
2. If all $L_x$ vanish identically on $A$, then so do all $B_x$.

For a fixed fibre label in Lemma 7.3(i) the two forms represent the
transfer evaluation and the local defect. In part (ii) one works on the
subspace of unstable tests, where the stable evaluation is zero. The
statement assumes the rational kernel inclusion, the local constancy
of the evaluations and the indicated hypotheses on the transfer. It
does not construct the global torus or the tests realizing them.
