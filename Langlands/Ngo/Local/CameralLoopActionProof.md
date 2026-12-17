# Proof of arithmetic descent to loops

`Langlands.Ngo.Local.cameralLoopAction` proves
[`CameralLoopActionStatement`](CameralLoopAction.md). This construction
supplies the semilinear maps used to compare the local groups of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9, pp. 49–53,
in the arithmetic setting of §8.2.4, p. 143.

By [`fixedWeilDescent`](FixedWeilDescentProof.md), evaluation at the chosen branch is
injective and its image consists of homomorphisms \(p:X\to L^\times\)
satisfying \(p(\alpha_i x)=\theta_i(p(x))\) for every \(i,x\).
For each \(j\), take the \(i\) given by the two intertwining equations.
Then \(x\mapsto\phi(p(bx))\) satisfies descent at \(j\), since
\[
  \phi(p(b\alpha_j x))=\phi(p(\alpha_i b x))
  =\phi(\theta_i(p(bx)))=\theta_j(\phi(p(bx))).
\]
The lemma `liftThroughRange`
chooses a preimage and uses injectivity to verify the group law.
Injectivity also gives uniqueness even among maps of sets.

Assume now that \(\phi\) and \(b\) are bijections. The resulting
endomorphism \(S\) is injective by surjectivity of \(b\),
injectivity of \(\phi\) and faithfulness of evaluation.
For surjectivity we need matching inertia elements in the opposite
direction. Equality \(\theta_i=\theta_j\) implies \(\pi_i=\pi_j\)
by equivariance of the branch and freeness of its Weyl orbit.
In `reverseCompatibility`, choose an inertia representative \(j\)
for each Galois element and choose \(i\) matching \(j\). This
gives a self-map \(\theta_j\mapsto\theta_i\) of the Galois group.
The relation \(\phi\theta_i=\theta_j\phi\) and surjectivity of
\(\phi\) make this self-map injective. Finiteness makes it
surjective. Thus for any desired \(i\) we obtain a matching \(j\),
since the action on the lattice depends only on \(\theta_i\).

Given a descended \(p\), form \(q=\phi^{-1}p b^{-1}\) on the
lattice. To check its descent at \(i\), choose such a \(j\),
write the argument as \(b x\) and apply \(\phi\). The required
equality reduces to descent of \(p\) at \(j\). Hence \(q\)
comes from a generic point, and \(S\) takes it to the original
point by injectivity of evaluation.

Finally both factors of \(w_0=l\circ\mathrm{targetLoop}(i)\)
are bijective by hypothesis, so define \(R=w_0^{-1}Sw_0\) on loops.
Bijectivity is preserved, and the composite of \(w_0\) with
branch evaluation is injective, proving the claimed uniqueness.
