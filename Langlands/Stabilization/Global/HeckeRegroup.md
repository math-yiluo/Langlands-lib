# The radius decomposition of a semi-finite adelic trace

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.3 (iii)–(v), pp. 1207–1208, use a trace summed over
infinitesimal characters. Arthur, *The endoscopic classification of
representations*, §3.2, (3.2.3), fixes the size of the imaginary part.
`HeckeRegroupStatement` relates these conventions for a semi-finite
family on an `AdelicSpectrum`, assuming `AdelicUnitSumStatement` and
`AdelicLevelSumStatement`.

For the spectral norms $N$, `Shell N t` consists of the infinitesimal
characters $\nu$ with $N_{\rm im}(\nu)=t$. The value `piece S N a t f`
is the sum over this set of the traces `S.traceAt a ν f`. On a test $f$
with the prescribed unit outside an admissible $V$, the inner sum over
$c^V$ of the traces on the individual parts gives exactly that trace
at $\nu$. The resulting sum over the shell is absolutely convergent.
This formulation retains the order of the two sums.

All imaginary sizes are nonnegative by the Euclidean norm formula.
The shell sums over $t\geq 0$ have sum `S.trace a f` on every test.
Taking the shell commutes with subtraction of two semi-finite coefficient
families on the same spectrum. The latter assertion permits the proper
subtraction of X.5.8 to be evaluated one radius at a time.
