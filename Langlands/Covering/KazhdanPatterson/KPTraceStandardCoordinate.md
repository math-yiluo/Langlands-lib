# Standard compact tests under the finite completion comparison

The ordinary spherical Hecke operators use the canonical uniformizer in the
finite completion viewed as a p-adic field. The local orbital integrals use
the completion for the associated absolute value. This module compares
those conventions for rank $r+1$ at a finite place $v$ of a number field.

`kpTraceStandardCoordinate` transports matrices entrywise using the inverse
of `adicComparison`. The lemma `level` identifies the two integral subgroups.
Indeed, on each entry of the matrix and its inverse the integral conditions
are equivalent to the same bound on the norm. Since the field comparison
identifies valuation rings, the pulled-back valuation is equivalent to the
original valuation. In each direction the uniformizer bounds all elements
of valuation strictly below one. This proves `valuation`, which compares
the transported canonical uniformizer with any uniformizer on the orbital
side.

`kpTraceStandardRepresentative` pulls back the standard diagonal built from
the specified uniformizer. Its inverse times the canonical diagonal has
unit entries on the diagonal by `valuation`, so belongs to the spherical
subgroup by `level`. Thus `standard` identifies the standard Hecke element
with the normalized double-coset function of the pulled-back representative,
using the original spherical Haar measure. These are elementary transport
lemmas for the two local group models used in the trace comparison.
