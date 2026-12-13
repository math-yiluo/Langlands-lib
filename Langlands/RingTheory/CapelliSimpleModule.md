# A Capelli identity bounds the dimensions of simple modules

`HasCapelliIdentity K A n` means that the alternating product `capelli` from
`CapelliTrace` vanishes for all choices of the two multiplier families and
all input tuples of length $n$. The identity descends through a surjective
algebra homomorphism by lifting each entry.

Suppose $K$ is uncountable and algebraically closed. On a simple $A$-module
of at most countable dimension over $K$, `endomorphism_scalar_of_countable`
from `CountableResolvent` makes every $K$-linear endomorphism commute with
all $A$-module endomorphisms. Extend any prescribed values on a finite
independent tuple linearly, then apply Jacobson density (`jacobson_density`)
to interpolate these values by a single element of $A$.

For an independent tuple $v_0,\ldots,v_d$, choose $x_i$ sending $v_0$ to $v_i$
and $l_i$ sending $v_j$ to $\delta_{ij}v_0$. With right multipliers equal to
one, the product indexed by a permutation fixes $v_0$ if the permutation is
the identity and kills it otherwise. This contradicts the identity of length
$d+1$, so the module has dimension at most $d$. Interpolation on a basis now
gives a surjection from $A$ onto its full matrix algebra of operators.

For $A$ itself of at most countable dimension, apply the result to quotients
by maximal left ideals. Testing on the class of one shows that the common
kernel of matrix quotients of size at most $d$ lies in the Jacobson radical.
The same argument applies in every two-sided quotient, and
`isNilpotent_of_mem_jacobson` gives elementwise nilpotence there. Hence the
criterion in `CocentreTraceDetection` applies in prime characteristic $p>d$.
If all these matrix traces vanish on $a$, then for some $n$ the class of
$a^{p^n}$ in the ordinary additive cocentre is zero.
