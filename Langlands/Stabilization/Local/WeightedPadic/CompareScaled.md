# A fixed Haar factor on the unitary parameters

`StandardChart.Return.compare_scaled` refines the numerator comparison of
`ReturnBlock` by retaining the constant from the change of Haar measure. It
uses a presentation of a common Levi and a map $\varphi$ from the complex
twists to the unramified characters of that Levi. The inverse image of the
initial region of the continued pair is assumed nonempty.

Let $I,I'$ be the maps packing the two fixed spaces into the compact pictures,
$P/d$ the continued pair pulled back along $\varphi$, and $A/q$ the block
fraction. `ReturnBlock` supplies a constant $c\ne 0$ from the integral
comparison. On the pulled back initial region, the proof applies a linear
left inverse of $I'$ to $P I$ and scales by $c/d$ to exhibit the block integral.
This gives a nonempty open set on which uniqueness of that integral yields

$$
d\,I'A v=q\,c\,P I v.
$$

Both sides have finite Laurent expansions for each $v$. The identity principle
extends this equality to all complex twists. Each denominator has a nonzero
Laurent expansion since the two are simultaneously nonzero somewhere in the
initial region. Thus their common nonvanishing locus on the unitary parameters
is open and dense. Cancelling there gives $I'(A/q)v=c(P/d)Iv$. The constant
persists in the comparison of Hermitian forms on the fixed spaces.
