# From a generic support row to a specialized stalk

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4,
compares two supports under strict inclusion. Let $B_n$ be the perverse
summands belonging to the larger support. Take $y$ generic on this support
and $x$ generic on the smaller one. The construction below is stated for
any two points at which the indicated data are available.

## Data at the two points

`HasRowSpecialization` uses a fixed ordinary degree $k$ at $y$, intended
to be the negative of the dimension of the larger support. It asks for
a group $G$ acting on the larger Tate space $W$ and on each column
$H^k(B_n)_y$, with semisimple column representations and equivariant cap
action on the sum. A local group $\Gamma$ maps to $G$. A linear injection
from the smaller Tate space $V$ into $W$ has pointwise fixed image and a
stable complement for $\Gamma$. For each $m$ one needs
[transport of the equivariant endomorphisms](CapTransport.md) to the
sum of $H^m(B_n)_x$ preserving the caps for the given injection.

`HasRowSpecialization.of_tate` takes the split injection from
[`HasFixedSplitTateImage`](../Support/StrictLocalTateSplitting.md).
Given a lift $\beta$ of the smaller abelian quotient, the map is the
composite of $\beta$, specialization and projection to the larger
abelian quotient. The restriction of the action on $W$ must agree with
the action descended to this quotient. The cap transport must use this
same composite.

## Freeness

`HasRowSpecialization.free` assumes a perverse sum and retracts exhibiting
$B_n$ as summands, the lowering condition at $y$, finite dimensional Tate
spaces, compatible scalars and freeness in degree $k$ at $y$. It uses
[boundedness of the perverse sum](FiniteRows.md) for finiteness at $x$.
The [columnwise transfer](GradedCap.md) then gives freeness over
$\bigwedge V$ in each ordinary degree $m$ at $x$. Construction of the
geometric monodromy representations and the endomorphism maps remains
an input to this implication.
