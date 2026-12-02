# Local induction of cardinality Swan conductors

`Langlands.Henniart.Laumon.CardinalSwanInductionStatement` is proved by
`cardinalSwanInduction`. Let \(K\) be a nonarchimedean local field of positive
characteristic, \(\Omega\) a separable closure, and \(E\) a finite intermediate
field with local-field realization `S`. For a discrete
\(\operatorname{Gal}(\Omega/E)\)-action \(A\) on a finite abelian group, the theorem
gives the different exponent \(\delta\) from
\(\mathfrak D_{E/K}=\mathfrak m_E^\delta\) and proves

\[
  \operatorname{sw}_K(\operatorname{CoInd} A)
   = f_{E/K}\bigl(\operatorname{sw}_E(A)+(\delta+1-e_{E/K})\log |A|\bigr).
\]

Here \(f_{E/K}\) and \(e_{E/K}\) are the residue degree and ramification index.
For \(F=K,E\), `absoluteCardinalSwan` integrates
\(\log(|A|/|A^{G_F^t}|)\) over positive \(t\), using the absolute upper
ramification groups. When \(F\) is a Laurent series field with its chosen
separable closure, this is `cardinalSwan` along the identity. The formula uses
finite abelian groups of arbitrary order, with open stabilizers.

## Proof

1. For a homomorphism \(j:H\to G\) and a normal subgroup \(P\) of \(G\),
   `coinducedActionFixedEquiv` evaluates a \(P\)-fixed equivariant function on
   representatives of the right cosets of \(j(H)P\). The representative values
   lie in \(A^{j^{-1}P}\). Every \(g\) decomposes as \(j(h)c r\), where \(c\) is
   the representative and \(r\in P\). Its function value is then the value
   at \(c\) acted on by \(h\). Changing the decomposition changes \(h\) by an
   element of \(j^{-1}P\), so the construction and evaluation are inverse.
   The cardinalities are \(|A^{j^{-1}P}|^{[G:j(H)P]}\) for the fixed elements
   and, for injective \(j\), \(|A|^{[G:j(H)]}\) for the full coinduction.
2. The finite discrete action has an open kernel, so it is cut out by a finite
   Galois extension of \(E\). Choose a finite Galois level \(M/K\) containing
   this extension and \(E\). The kernel of restriction to \(M\) over \(K\)
   lies in the image of the inducing group and is normal. Its conjugates
   therefore act trivially on the values of the coinduced functions.
3. For an action factoring at a finite level, any two subgroups with the same
   image at that level have the same fixed elements. The upper ramification
   group has the same image as `finiteLevelLowerGroup` at index
   \(i=\lceil\psi(t)\rceil\). For \(i\geq 1\) this index is constant on
   \((\varphi(i-1),\varphi(i)]\), of length \(|G_i|/|G_0|\) over \(K\), and
   the integrand vanishes once the finite lower groups are trivial.
   `absoluteCardinalSwan_eq_sum` proves integrability and the finite weighted
   sum by splitting the integral along these intervals.
4. Put \(J=\operatorname{Gal}(M/E)\) and \(G=\operatorname{Gal}(M/K)\).
   The lower groups satisfy \(J_i=J\cap G_i\). The fixed-element count
   gives the logarithmic codimension \([E:K]\log |A|-
   [G:JG_i]\log |A^{J_i}|\) for the \(i\)-th summand over \(K\). The identities
   \([G:JG_i]|G_i|=[E:K]|J_i|\) and \([E:K]|J_0|=f_{E/K}|G_0|\)
   give the \(E\)-summand with weight \(f_{E/K}\). The remaining weights sum to
   \(f_{E/K}(\delta+1-e_{E/K})\) by `SwanInduction.level_arithmetic`, which
   uses the finite conductor induction formula for the trivial representation.

## Sources

Raynaud gives the torsion Swan induction formula over an algebraically closed
residue field in §1, Proposition 1 (c), printed p. 131. The cardinality formula
above uses fixed-element counts in a finite discrete module. Its arithmetic
terms come from Serre's Artin conductor induction formula, *Local Fields*,
VI §2, Proposition 4 and its corollary, printed pp. 101–102. Passing to the
positive lower indices removes the inertia term. [M. Raynaud, Séminaire
Bourbaki 286 (1965)](https://www.numdam.org/item/SB_1964-1966__9__129_0/).
