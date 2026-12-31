# Rational descent from the orbital classes of one label

`ClassRationalDescentStatement` is a sufficient criterion for the
noncentral rational comparison and sums of James Arthur, *A stable trace
formula II. Global descent formulas*, Proposition 2.1, (1.4) and (2.8).
The criterion separates the invariant coefficient calculation at a single
label from the comparison by induction.

## Hypotheses

Assume descendant levels, unipotent raw projection, invariant Levi
transport and the descendant dimension bound. For a number field and a
fixed central quotient of global reductive K-groups the assertion holds
for all sufficiently large finite sets of places. Take a resolved
coefficient system with raw families, a case in that system and the
induction hypothesis on its strictly smaller cases.

For a group that is not quasi-split, assume the z-extension and character
reduction data in the statement. These include the identification of the
original family, equality of derived dimensions, the trace system,
character projection data and single-group descent for admissible
noncentral extended elliptic labels in the non-quasi-split, simply
connected derived case with trivial central subgroup.

Fix an admissible noncentral label \(a\) of the extended elliptic set.
The additional inputs are as follows.

* `AgreesOver` equates masses of realized rows in the same simultaneous
  rational class over the given semisimple image, subject to the level
  conditions and nonzero semisimple weight.
* `SystemCover` at the orbital label of that image supplies a measured
  orbit with system inputs on every fibre index admitting a bounded
  representative. The inputs include ordinary descent at rational Jordan
  pairs and finiteness for the unipotent labels.
* `LiftSum` is required only for orbital classes mapping to \(a\). It
  assumes the invariant coefficient expansion using the unipotent factors
  of lifts and finiteness of the semisimple images of their support. The
  terms include both the central-unit and the rational component
  stabilizer divisors of Arthur, *A stable trace formula I. General
  expansions*, (2.4) and (2.6). The condition is vacuous if \(a\) is
  outside the orbital basis.

## Conclusions

The invariant and endoscopic coefficients at \(a\) agree. Both vanish
if no rational fibre index admits a bounded representative. This includes
the empty rational fibre.

There is a unique finitely supported function \(g\) on this fibre with
the following properties. It vanishes at indices without a bounded
representative and is identically zero outside the discrete elliptic
set of labels. At each index with a bounded representative there is a
measured presentation. For every presentation at \(d\), the possible
`ComponentSum` pairs are exactly \((g(d),g(d))\). This uses a common
ambient scalar and a normalized finite component orbit after compatible
rescaling, or two zero values when no unipotent line matches.

Every function agreeing with \(g\) at the indices with bounded
representatives gives both outer rational sums. `HasRationalSum` requires
finite support after weighting and the sum identity for every choice of
rational representatives in the quotient. The weight tests ellipticity
and simultaneous adelic conjugacy into the images of the prescribed levels
outside the set of places.
