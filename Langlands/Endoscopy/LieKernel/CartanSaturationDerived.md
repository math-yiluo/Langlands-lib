# Cartan parameters under central splitting

Let $Z$ be the centre and $D=[L,L]$ the derived ideal. In the finite dimensional case with Killing central quotient, `centerProdDerivedEquiv` identifies $Z\times D$ with $L$ by addition. Write $p$ for the projection `derivedPart` and $i$ for inclusion of $D$.

The discriminant is the determinant of the adjoint operator on the quotient by its kernel. The lemma `discriminant_of_projection` applies to a surjective linear map intertwining two adjoints when the source kernel is the preimage of the target kernel. It constructs the induced map on the two quotients. The kernel condition gives injectivity, and lifting representatives gives surjectivity. The resulting equivalence conjugates the induced operators, proving equality of their determinants. For $p$ the required kernel identity follows from
$$
\operatorname{ad}_L x=i\circ\operatorname{ad}_D(p x)\circ p.
$$
Since $p$ is a Lie homomorphism, this yields `discriminant_derived`.

Any adjoint kernel $T$ contains $Z$. For such a subspace write $T'=i^{-1}(T)$. The linear equivalence `splitParam` from $Z\times T'$ to $T$ is the restriction of addition. Indeed, subtracting the central component from a point of $T$ leaves its derived component in $T$. For a parameter with kernel $T$, the projected parameter has kernel $T'$ by the kernel identity and $p\circ i=1$.

Every Lie automorphism preserves $D$ in both directions by functoriality of the derived series. Its restriction `derivedAut` is again a Lie automorphism. If $D$ is Killing its centre is zero. Hence an automorphism of $L$ fixing $Z$ pointwise carries a parameter $(z,x)$ to $(z,y)$ with $y$ in the saturation of $\{x\}$ inside $D$. This is the inclusion used in `sat_splitParam`.
