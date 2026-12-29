# Recovering the integral characters in the point comparison

`ArthurCharacterLaws` concerns the perturbations in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(2), p. 186, and II.1.5(1)–(2), pp. 194–196.
It uses the ordinary bound in II.1.9, proof of the lemma, (7),
pp. 212–213. The link with the character lattice comes from the
height normalization in `ArthurData.root`,
\[
 (\alpha,H_M(\mathrm{cen}(t)))=\log|\chi_\alpha(t)|_F.
\]
Here the height is projected to the Levi flat and
\(|\varpi|_F=q^{-1}\) for a uniformizer and residue cardinality \(q\).

On the nonzero restricted roots of a `PointPerturbation` the integral
character vectors are the restriction of a real linear map, after
casting their entries to real numbers. Each vector is nonzero. If
\(\alpha,n\alpha\) both occur then \(n\le6\) and
\(\chi_{n\alpha}=n\chi_\alpha\) in additive character notation.

Suppose the centralizer roots of the `ArthurCorrection` are the
injective linear image of the nonzero restrictions of a finite
crystallographic root set to a Levi flat. Their positive integer
strings from indivisible roots partition the centralizer roots.
If the residue characteristic exceeds six, `ArthurBalance` holds,
the modified and Arthur sums agree near one off the walls,
and their limit values coincide. Convergence of the modified sum
then implies convergence of Arthur's sum to the same value.
Both sums use the same orbit quotient measure, discriminant square
root, twisting character and imaginary half parameter. The assertion
concerns a point chart with the stated root realization. It does
not construct the realization or assert convergence from root data.
