# Arithmetic twists and the character expansion

We derive the arithmetic Frobenius convention for the scheme count from `CharacterTwistAverage`. The calculation is relevant to the translated Frobenius equation in the weighted point count. It separates the sign in the Fourier projection from any choice of valuation coordinates for the translating element.

Suppose an equivariant pair of automorphisms $σ,τ$ acts on an abelian group and on a set on which the group acts. Applying $τ$ to $p\cdot τ^{-1}(x)=x$ gives $σ(p)\cdot x=τ(x)$. Thus `reverseTwist` is the identity on underlying points between this fixed-point set and that for $σ(p)^{-1}\cdot τ(x)=x$.

Take $σ,τ$ to be geometric Frobenius on the geometric group and scheme points, respectively. Let $S$ be a finite abelian group identified with the Frobenius coinvariants of the geometric group. For each $l\in S$ take a representative $r_l$ of class $l$. Define $f(l)$ to be `arithmeticCount` at $r_l$, counting fixed points of $r_l$ times arithmetic Frobenius. Then $σ(r_{-l})^{-1}$ has class $l$ and the corresponding geometric Frobenius count is $f(-l)$.

Apply `character_of_representatives` to these geometric twists and the character $-ψ$. Its coefficient equals the Fourier coefficient of $f$ at $ψ$ by reindexing with negation. The character on translations, `arithmeticCharacter`, now evaluates at $p$ as $ψ([p])$ after identifying the coefficient field with the complex numbers. Consequently `arithmetic_character` realizes the coefficient by the alternating trace of geometric Frobenius on the simultaneous pullback eigenspaces of compactly supported cohomology. Choosing these restrictions for every character, `arithmetic_expansion` applies finite Fourier inversion to obtain
$$
 f(l)=\sum_{ψ}ψ(l)\,T(ψ)
$$
where $T(ψ)$ denotes that trace transported to the complex numbers. This argument uses the finite field, auxiliary prime, finite type and separatedness hypotheses of the scheme trace calculation. A separate identification of fixed-point counts is needed when applying the formula to groupoid cardinalities.
