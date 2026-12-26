# Compact derivatives of a translated flat section

This is an analytic estimate for the use of induction in stages in AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It follows from the flat transport formula and the derivative bounds in `ArchimedeanHeightWords`.

For a unitary Hilbert representation `σ` of the zero Levi of `P`, an affine complex parameter line `p` and any fixed word `w` in the real Lie algebra, `CompactWordEstimate.flatOrbit_word` gives a natural number $m$. For every flat family $f$ there is a constant $C\geq 0$ such that for each ambient group element $g$ the compact restriction of the right derivative of word $w$ of `flatOrbit σ p f g z` is holomorphic in the supremum norm on $|z|<2$. Its norm there is at most $C\,\mathrm{scale}(g)^m$. Only the constant may depend on the input family.

Write $p(z)=x+zd$ and let $H$ be the Iwasawa height. Applying the two transports on either side of translation by $g^{-1}$ gives the following function before taking derivatives and restricting to the compact subgroup.

$$
k\longmapsto e^{z d(H(k))}e^{-z d(H(gk))} f(0)(gk).
$$

`CompactWordEstimate` packages the two assertions for families indexed by arbitrary inputs. It is stable under finite sums and pointwise scalar multiplication. The latter uses the continuous bilinear map on spaces of continuous functions. The iterated product rule `word_smul` retains the multiplicities of the pairs of subwords. The scalar derivatives have joint continuity and pointwise holomorphy by `ModerateScalar.height_word`, which yield holomorphy in compact supremum norm by `differentiableOn_continuousMap_of_apply`. For the fixed vector the compact function is constant in the parameter, and `rightWord_growth` gives its polynomial bound. Left translation commutes with the right derivatives, and submultiplicativity of the scale and boundedness on the compact subgroup control the evaluation at $gk$. Applying the product rule twice gives the estimate.
