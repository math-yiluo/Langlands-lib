# Geometric adelic cosets in branch coordinates

Let \(V\) be a set of places. At each \(i\) take a group \(G_i\) with
Lang subgroup data \(S_i\), giving an integral subgroup \(K_i\) and
a Frobenius endomorphism preserving it and satisfying the Lang
surjectivity condition there. Choose positive degrees \(d_i=n_i+1\).
Use `cycle` to form \(d_i\) copies of \(G_i\) with the cyclic Frobenius
and form `geometricProduct` by taking the restricted product with
respect to \(K_i^{d_i}\).

`branchEquiv` is a bijection
\[
  \left(\prod_i' G_i^{d_i}\right)\bigg/\left(\prod_i K_i^{d_i}\right)
   \ \simeq\ \left\{(x_{ij})\in\prod_{i,j}G_i/K_i\ \middle|\
    x_{ij}=K_i\text{ for all but finitely many }(i,j)\right\}.
\]
These are coset spaces. `branchCoset` projects a representative to a
single branch and passes to its class. Membership in the full integral
subgroup is tested on every branch, so the projections are well-defined
and jointly injective. Finite support follows by taking the union of
the finite branch sets over the exceptional places. Conversely, choose
representatives for each coset. At places outside the projection of
the support, all such representatives are integral. They therefore
form a restricted product element and give the inverse after passage
to the quotient.

`branchCoset_smul` intertwines left translation with translation at
the selected branch. Number the branches at \(i\) from zero. Under
Frobenius the value at each successor is the old value at its predecessor,
while branch zero receives the Frobenius of the value at the last
branch. Both identities follow on representatives by the rotation
formula for `cycle`, including when \(d_i=1\).
