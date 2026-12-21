# Vanishing from a sum at three isomorphic places

`Langlands.Stabilization.Ordinary.Local.ThreePlaceVanishingStatement`
isolates the topological and finite group argument in James Arthur,
*A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §8, Lemma 8.1, pp. 118–124,
especially (8.2), (8.3) and the step after (8.7). This is a derived
statement. The arithmetic description of the closure in (8.7) is a
separate input.

## Hypotheses and conclusion

Let \(T,R,Q\) be abelian groups with topologies, with \(Q\) finite and
discrete. Let \(\pi:T\to Q\) be a continuous surjective homomorphism and
\(\rho:R\to Q\) a continuous homomorphism. Let \(A\subset T\) and
\(B\subset R\) be dense open sets, with \(A\) closed under inversion.
The closure of \(S\subset T^3\times R\) must contain every tuple with
\[
  \pi(x)\pi(y)\pi(z)\rho(r)=1.
\]
Suppose \(e:T\to\mathbb C\) and \(c:R\to\mathbb C\) are continuous on
\(A\) and \(B\), respectively, and satisfy
\[
  e(x)+e(x^{-1})=0 \quad (x\in A),\qquad
  e(x)+e(y)+e(z)+c(r)=0 \quad ((x,y,z,r)\in S\cap(A^3\times B)).
\]
Then \(e\) vanishes on \(A\) and \(c\) vanishes on \(B\). Values off
these open sets are immaterial. The statement does not require
continuity of the group operations.

## Relation to the torus

At three distinct places \(u_0,u_1,u_2\) of the set \(U\) of Lemma 7.2,
identify the local tori with \(T=T(F)\) and their strongly regular loci
with \(A\). The local functions agree under these identifications.
Group the remaining local tori into \(R\), their regular loci into \(B\)
and their sum into \(c\). The quotient in the application is
\(Q=\dot T_V/\dot T_{V,\dot E}\), where \(\dot T_{V,\dot E}\) is the closure
of the images of rational points bounded at all places in
\(W(\dot E,V)\setminus V\). Take \(S\) to be those images after regrouping
the factors. The three coordinate maps to \(Q\) must coincide under
the local identifications and be surjective, as in the use of (8.7)
on pp. 122–123. Their common map is \(\pi\), and the remaining coordinates
give \(\rho\). The product condition expresses membership in the kernel
of the quotient map. There is no assertion of unrestricted approximation
of local points by rational points.

The sum has coefficient one at each place. In the calculation on p. 123,
the contribution \(\varepsilon_0\) of the remaining places in the neutral
coset must be **zero**. Substituting the two identity cosets gives
\(\varepsilon_0=0\) since inversion forces the value on the identity
coset to vanish. This corrects the displayed value \(1\) in the text.
The conclusion for \(c\) on all of \(B\) follows once \(e\) vanishes,
since every coset of \(\pi\) meets \(A\) and the sum extends by continuity
to regular tuples in the closure. The identity of \(T\) itself need
not be strongly regular.
