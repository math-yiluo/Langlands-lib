# Elliptic finiteness and common central periods

`TraceImage.ellipticFiniteness` proves
[`EllipticFinitenessStatement`](TraceImageDescent.md) by applying
[`TraceImage.ellipticReduction`](TraceImageFinitenessProof.md) to
[`Generation.primitiveFiniteness`](PrimitiveFinitenessProof.md).

Fix a level $K$ and full lattice coordinates $e$ with target $\Gamma$.
Primitive finiteness gives a finite set of twist classes of primitive
tempered pairs with a nonzero $K$-fixed vector. The reduction chooses an
irreducible tempered representative for each class. Each visible primitive
trace is a scalar multiple of a trace in one of the resulting twist
families. The other visible generators belong to the subspace of proper
inductions. Taking spans gives the required inclusion modulo that subspace.

The reduction normalizes all representatives using the same central lifts
$c(x)$ of the heights $nx$ for $x\in\Gamma$ and a positive integer $n$.
Twisting each representative to cancel its central character on these
lifts leaves its family available for the spanning argument. Averaging the
characters of $\Gamma/n\Gamma$ gives a finite linear combination of phases
on $\Gamma$ equal to one at zero and vanishing off $n\Gamma$. At every
height $nx$ in its support, left translation by $c(x)$ preserves every
representative's trace on test functions.
