# Fixed schemes and root hyperplanes

`Langlands.Ngo.ToralWeylFreeStatement` is an algebraic auxiliary statement
for the Weyl covering on the regular locus in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §1.1, printed pp. 8–9. Let `P` be a reduced root datum
with finite root set, full finite free lattices and base `b`. Take a field `k`
with `GoodCharacteristic k b`. For every nonidentity Weyl element $w$, there
is a root $\alpha_i$ whose linear form belongs to the ideal

$$
(\,w(f)-f\mid f\in \operatorname{Sym}_k(k\otimes_{\mathbb Z}X)\,).
$$

Here $w(f)$ uses `toralAction k P w`. The ideal cuts out the fixed scheme, so
the assertion puts that entire scheme in a single root hyperplane, even before
passing to reduced subschemes. In particular the product of all root forms
belongs to this ideal and inverting it eliminates the fixed scheme. This is a
sufficient condition for freeness used to formulate the split calculation.
This module states the proposition.
