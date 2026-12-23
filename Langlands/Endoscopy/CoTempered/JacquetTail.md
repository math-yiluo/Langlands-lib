# The tempered tails of the two standard modules

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, and Appendix C.5, pp. 177–178, compare the ordinary parameters
after removing a string of negative derivatives. The comparison here turns
the identification of tempered representations in `JacquetRecovery.recover`
into simultaneous conjugacy of the matrices of their ordinary parameters.
It assumes the recovery data, the cuspidal label of the string, good parity
of the original tempered tail, and detection of good parity by occurrence
codes. It uses injectivity of the codes on the good tempered table.

`JacquetTail.weight` sums the degrees of the segments, each equal to its
length times the degree of its cuspidal representation. At first order
$k>0$ and with $s$ further single steps, `weight_removed` gives
$\deg(\delta)(k+s)$ from $k-1$ singletons and one segment of length $s+1$.
This includes $s=0$. The singleton constituent identity on the cuspidal
line identifies $\deg(\delta)$ with the dimension of the original Weil
label. The parameter of each standard module contains both the segments
and their conjugate duals. Consequently, if the inducing degrees differ by
$2\deg(\delta)(k+s)$, the two tempered tails have equal degrees.

`compareA` uses the derivative block formula `residualA` and its tempered
labels to verify this degree difference for $k=m$ and $s=(t-d)/2$.
`compareB` uses `residualB` and the predecessor condition for $k=m-1$ and
$s=0$. Both apply `compare`. The common family and the equality of degrees
determine the same group index, including the discriminant or the unitary
extension. The recovered equality of the representations now identifies
the two occurrence codes. Detection of good parity puts the second tail
on the good tempered table, so injectivity identifies their keys.

Finally `JacquetSource.Tail.simConj` compares two readings of that key over
the same place. The Weil coordinates coincide because both agree with the
base map. Conjugate Arthur representatives have equal traces at the Arthur
identity. Complete reducibility and equality of characters then give the
same L-class, hence simultaneous conjugacy. This supplies the tempered
comparison used in `JacquetInduction`.
