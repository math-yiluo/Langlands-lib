# The root functions in the stable geometric coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.3 (pp. 695–696), compare the stable weighted integrals
on \(SA^{\tilde M}(V,\mathcal O)\) for a proper Levi \(\tilde M\).
`System.WeightIndependenceStatement` gives this comparison for any
two admissible systems in a family with the recursion, transfer and
rational orbital identities specified below. Taking the second system
to be `RootStrata.unscaled` gives the comparison with the unmodified
integral. The conclusion includes equality for the invariant weighted
forms on the same coefficient.

## Systems of functions

In VI.1.10 (pp. 604–605) the strata of the twisted torus are connected
pieces with constant centralizer root system. `RootStrata` takes the
finite set of strata, root sets and the Weyl and Galois actions as data.
Identifying them with those of the ambient group is part of using
these coordinates. `Scale` gives positive rational values on the roots.
On each irreducible component the values are constant or proportional
to the squared root lengths. This uses `Local.Weighted.AdmissibleB`,
including the symmetries under negation and root reflections. Transport
by the Weyl group and by Galois preserves the values across strata.
Each value must be a unit at every finite place outside \(V\).

## Weighted forms and assumptions

`WeightedFamily` indexes occurrences of a fixed Levi entry in possibly
different ambient entries. Each occurrence identifies the Levi group
and intertwines the twists at the chosen origins. Invariant and stable
weighted forms are linear maps of distributions in fixed measure
coordinates. The orbital distributions at rational points, the stable
transfer-orbital subspaces `allowed`, and the identification of the
weighted forms with geometric integrals are inputs. The statement assumes
that `allowed` consists of stable distributions and contains the stable
coefficients, and that each invariant coefficient of a rational class
is in the span of the rational orbital distributions.

* `RationalIdentity` is independence for the rational orbital
  distributions, as in VI.1.14 (p. 607).
* `StableRecursion` is the subtraction in VI.4.1 (p. 678), with the
  identity parameter omitted. It compares the stable weighted form
  pulled back to ordinary tests with the invariant weighted form minus
  a sum of smaller stable weighted forms.
* `TransferIdentity` is the comparison of VI.4.8 (p. 692) with the
  endoscopic parameter expansion displayed in VI.4.5 (p. 686).
  It evaluates an invariant weighted form on a transferred distribution
  using stable weighted forms with the endoscopic Levi as bottom group.

Each series is supplied once for all systems. Its terms give the smaller
ambient occurrences, the ambient transfer rows and the induced systems
of functions. The series uses `Local.Weighted.endoscopicWeighted` with
the matrix centre indices and ellipticity cutoff. The Levi numerator
is one in the stable subtraction and is the index for the Levi datum
in the transfer identity. Realization by the effective parameters of
VI.4, including the identifications of their centres and root functions,
is an input to the two identities. The section on stable tests used
in these identities evaluates a stable distribution on any lift.
The conclusion on stable tests uses the descended functional itself.
