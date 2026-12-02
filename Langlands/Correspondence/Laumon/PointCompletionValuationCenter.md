# Valuation centers of point completion choices

Module `Langlands.Correspondence.Laumon.PointCompletionValuationCenter`, namespace
`Langlands.Henniart.Laumon`.

`PointCompletionChoice.isValuationCenter` shows that the valuation of a point
completion choice restricts to a valuation centered at the given point of the
integral scheme. On the chart of the choice, `valuation_algebraMap` and
`comap_eq` identify the strict inequality locus with the prime ideal of the
point. The affine center criterion then gives the statement on the stalk.

`PointCompletionChoice.exists_algEquiv_of_valuationCenter` applies to a
valuation of the separable closure whose restriction to the function field
is centered at the same point. The chart section ring must be Dedekind and the
point must give a nonzero prime in it. The affine center criterion shows that
the valuation agrees on the chart with the two tests required by
`exists_algEquiv_valuation_le_one_iff`. A nonzero element of the center prime
supplies the other input. The output automorphism is the inverse of the one
in that conjugacy theorem, so precomposing the choice's valuation with the
output gives the valuation ring of the supplied valuation.

This applies Serre's transitivity of the Galois action on primes over a common
base prime, *Local Fields* (`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`),
I §7, Proposition 19, printed p. 20. The conjugacy theorem uses the profinite
form of transitivity.
