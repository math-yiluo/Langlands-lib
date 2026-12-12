# Local bounds for compact families of scalar regularizations

`Langlands.Analysis.Meromorphic.CompactRegularizationBoundStatement`
concerns a family of scalar functions on a second-countable complex normed space.
Each function is meromorphic with the same open dense regular set. At each regular
point the family is given by a continuous linear functional on a Baire topological
vector space of inputs. A compact family of inputs admits holomorphic
regularizations on an open neighbourhood that agree with the product of the
meromorphic value and a given continuous scalar weight at regular points.
`exists_locally_uniform_bound_of_meromorphic_evaluations` obtains a bound on a
possibly smaller neighbourhood that works for the entire compact family.

The proof uses the scalar meromorphic presentations of Bernstein–Lapid §3.1
formalized in `AnalyticSystems`, the scalar identity theorem in `ScalarIdentity`,
and `exists_division_line` from `UniformSliceDivision`. For each input a local
presentation gives a complex circle on which the denominator is nonzero, with
the enclosed disc contained in the regularization neighbourhood. Compactness
and continuity give a bound for the weighted quotient on a finite union of
basis opens containing the circle.

Bounds by natural numbers on the regular part of such unions define a
countable closed cover of the input space. By Baire category one member has
interior. Subtracting evaluations gives a bound near zero in the input space,
and scaling gives a bound on the compact family. Density extends that estimate
across the regular set's complement on the chosen open union. Nearby translates
keep the circle in that union and the disc in the holomorphic neighbourhood,
so Cauchy's estimate of order zero gives the required bound at the centres.
