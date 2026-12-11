# Global similitude trace inputs from the regular elliptic cutoff

`SimilitudeGlobalTraceInputsOfCutoff D` gives the trace input implication for a
pair of adelic tensor tests on the normalized compact quotients attached to `D`.
The finite tensor factors include the stabilizing place `D.v₁`. There the
ordinary factor is supported on regular elliptic elements, and the twisted
factor is supported on points with regular elliptic stable norm.

The conclusion is `SimilitudeGlobalTraceInputs` for the two global test
functions. It includes a finite convolution decomposition, trace-class
operators, and ordinary and twisted finite geometric expansions with the
specified regularity of their rational representatives.

This proposition isolates the cutoff input to the trace expansion in
`SimilitudeStableBaseChangeGlobalTests`. The tensor identities control the
support at `D.v₁`, and the ordinary and twisted expansions use the compact
positive rational quotients and their trace normalizations. This is the
simple trace formula step of Labesse, *Fonctions élémentaires et lemme
fondamental pour le changement de base stable*, §6, pp. 528–529.
