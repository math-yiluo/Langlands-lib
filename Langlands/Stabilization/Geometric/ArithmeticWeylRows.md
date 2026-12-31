# Local rows from representative extension data

In Arthur, *A stable trace formula I*, §8, (8.1) and Proposition 8.1,
p. 105, a single element of the Levi datum supplies both the argument
of the transfer sum and the argument transported to each extension.
This module constructs `Pullbacks.LocalRows` using this common element.
The reduction to tests at generators and representatives is internal to
the Weyl orbit description.

## The extension coefficient

`Enumeration.Generators` specifies elements of the stabilizer whose
images generate the outer group. It requires the extension coefficient
to be unchanged when a generator carries one enumerated mark to
another. `Generators.coeff` regards the coefficient as a function on
the extension marks via the inverse enumeration. Subgroup closure
induction gives invariance under the entire outer group. Applying this
to a lift carrying the selected representative to a given mark proves
equality with the representative coefficient.

`RepresentativeWeights` checks the ratio of the two centre orders
at the original Levi and the marked ambient flag for each extension
orbit. `RepresentativeWeights.coeff` combines the preceding invariance
with `Actions.coefficient`, the identification of the orbit by
`classify_eq_lookup`, and `GlobalWeights.order_eq` for each centre.
It recovers the `iLevi` normalization for every extension.

## A visible reference label

`Reference` specifies a model element, arithmetic transport of the
target entries along the generators, a reference transfer row, and
the ordinary orbital comparison at the base. It also requires the
following tests for that element.

* At each product position, `ProductPairs` compares the added tests
  with the reference row under the prescribed Weyl action on classes.
* At each flag of a selected extension, `FlagComparison` gives
  arithmetic data for an added coordinate and `ExtraTests` for that
  coordinate after transport to the common place convention.

`Reference.localRow` first applies `profiles_of_arithmetic` to the
generators. It obtains the measured product comparisons from
`measured_of_pairs`. At each flag `entry_of_coordinate` uses the raw
families, membership of the levels and the conjugacy measure theorem
to compare the ordinary part of the stable recursion. The retained
`ExtraTests` identify the proposed index with the projected one by
`flagTest_of_extra`. Finally `References.localRows` combines this
construction for each visible label with the coefficient calculation.
Existence of the actions, comparisons and test data remains a hypothesis.
