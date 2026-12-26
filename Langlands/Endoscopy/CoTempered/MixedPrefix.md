# Maximality along the mixed Jacquet word

`Langlands.Endoscopy.CoTempered.MixedPrefixStatement` is an internal lemma for the Jacquet calculation of [AGIKMS, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3) in case (4c) of Lemma 7.2.3. It isolates a vanishing used to pack consecutive negative derivatives into a segment.

Fix `I : MixedComponentSelect.FamilyInput` and a chain satisfying `C.CaseC`. Put $m=C.m$, $d=C.d$, $t=C.t$ and $s=(t-d)/2$. A length $e$ denotes exponent $(e-1)/2$ on the positive side and its negative on the other side. For an operator family $J$ write

$$W_j(J)=J_{d+2j}\cdots J_{d+2}J_d^{m-1},\qquad 0\leq j\leq s,$$

where $W_0(J)=J_d^{m-1}$. Then $J_{d+2j}W_j(J)$ kills the atom at the swapped occurrence for the positive family `I.T.jac C.ρ` and the atom at the inducing class for the negative family `I.run.N`. All powers here are undivided and the equalities hold in the additive monoid of finite multiplicity lists.

This uses the spectrum, highest derivatives, even standard modules, higher multiplicity-one bounds and Aubert comparisons packaged in `I`. The assertion concerns the endpoint of each prefix, including $j=0$ when $d=t$. It does not assert nonvanishing of a prefix or that extra derivatives at arbitrary other lengths vanish.
