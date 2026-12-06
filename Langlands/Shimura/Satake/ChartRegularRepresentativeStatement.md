# Regular representatives of chart cocharacters

Assume that \(p\) is unramified in \(K\) and that the chart rank is positive.
For each chart cocharacter \(m\) and Weyl element \(s\),
`ChartRegularRepresentativeStatement` supplies torus points of Iwasawa
valuations \(m\) and \(s m\) related by conjugation by the chart representative
of \(s\). Their diagonal matrix entries come from \(\mathbf Q_p^\times\).
The entries of the first point are distinct at each place and have the
prescribed valuations in \(\mathbf Q_p\). The entries of the second point are
the corresponding permutations.

The construction uses the lattice representatives of `ChartValuation` and the
permutation matrices of `ChartWeyl`. Multiplying a lattice representative by
the compact diagonal with entries \((1+p)^{n-1-2i}\) separates positions with
equal valuations. The exponents at opposite positions are negatives of one
another, so the perturbation has similitude multiplier one.
