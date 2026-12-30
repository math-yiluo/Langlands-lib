# Split cocharacters and motion on directions

This module relates `Chart.NormalizesSplitTorus` to the direction conditions
used for translating comparisons of leading terms. It uses the chart's
geometric torus to evaluate cocharacters while normalizing only the maximal
split torus specified in the hypothesis.

`EvaluatesCocharacter` prescribes the value of every labeled character on a
torus point as a power of the ground field uniformizer. The exponent is
given by an integral linear form on the lattice. `MovesCocharacter` asks for
conjugation between two such points. This condition passes through a chart
inclusion since `Restricts.torus_reverse` preserves all the labeled values.

A transport-fixed integral form is realized by a rational cocharacter in
the apartment. `InApartment.exists_cocharacter` expresses that form by
pairing restricted characters with a cocharacter of the specified maximal
split torus. Over the infinite ground field the rational point normalizer
acts by a torus automorphism. Composing the cocharacter with this automorphism
gives another fixed pairing by `InApartment.weight_transport`. Evaluating
at the uniformizer and using the conjugation formula gives `MovesCocharacter`.

The embedded uniformizer has infinite order. Consequently equal powers
imply equal exponents. Applying rational characters to the conjugation
equation gives equality on their restrictions. On the Lie algebra, the
adjoint action of either evaluated cocharacter is diagonal in chart
coordinates. An eigenvector of eigenvalue $π^n$ can only have root coordinates
of exponent $n$, and a nonzero toral part requires $n=0$. Thus if the
integral form is $M x$ for $M>0$, the projection at $q$ keeps that eigenvector
exactly when $n=Mq$. Conjugation takes eigenvectors to eigenvectors with the
same eigenvalue. Decomposing a vector into its toral and individual root
summands proves intertwining of the entire projections, including repeated
weights.

`MatchingCocharacters` requires a common fixed integral image of each fixed
integral pairing. Clearing denominators of a fixed rational direction and
dividing its integral image by the same positive integer gives
`MatchingDirections`. The one-field version supplies image directions in
any enclosing chart whose transport restricts to the given one.
