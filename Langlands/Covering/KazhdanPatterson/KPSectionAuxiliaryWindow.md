# A two-place neighborhood for elliptic powers

`HasKPSectionAuxiliaries C v x` says that $x^n$ is regular elliptic over
the number field and that a detecting family exists with a cuspidal
place $w$ and a further place available for isolation, both distinct
from $v$ and from each other.

`kpSectionAuxiliaryWindow` constructs a `HasKPSectionRationalWindow` for
this property at any prescribed local matrix at $v$. Choose $w$ away
from $v$ with both $n$ and $2$ units, and reserve a third place for
isolation. At $w$ take a matrix where the linear auxiliary test has
value one. Local constancy keeps this value on a neighborhood. Every
rational matrix in the resulting two-place neighborhood therefore has
regular elliptic power over the completion at $w$, hence over the number
field. The same nonzero value lets `exists_kpSectionAuxiliaries` supply
the required family. This is the local condition used with weak
approximation in the argument for Theorem 19 of Flicker and Kazhdan,
*Metaplectic correspondence*.
