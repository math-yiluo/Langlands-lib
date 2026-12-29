# Rescaling the centralizer measures together

This is a normalization lemma for `Counting.Pair` from `AubertCounting`. The aim is to normalize at the compact part of the full centralizer without changing the ambient measure or the counting measure in `SimultaneousTransfer.Components`.

`rescaleOrbit` multiplies the stabilizer measure by a positive scalar $c$ and the orbit measure by $1/c$. The formula follows by applying `QuotientIntegration.IsCompatible.smul_smul` to the scalar pair $(1,c)$. `Pair.rescale` performs this change for both stabilizers. The measure transported to the copy of the neutral subgroup inside the full stabilizer also scales by $c$. On the intermediate quotient the scalar pair is $(c,c)$, so the quotient measure remains counting measure.

If the compact part has nonempty interior and is compact, its Haar mass is positive and finite. `unitOrbit` normalizes this mass to one for a single stabilizer. `Pair.normalized` uses the reciprocal of the mass for the full stabilizer as the common scalar. `Pair.volume` computes the resulting full mass. No normalization of the neutral subgroup to mass one is asserted for a pair.
