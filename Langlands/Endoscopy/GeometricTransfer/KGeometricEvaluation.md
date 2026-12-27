# Geometric points in character coordinates

`RealPhase.evaluationEquiv` gives the coordinates needed to apply the phase criterion of `KSignCharacter` to groups of multiplicative type. The application concerns rational classes in real simultaneous transfer in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13. The construction here follows from `GroupScheme.multiplicativeTypeGaloisPoints`.

Let $L$ be a separable closure of $k$. Write $X$ for the group of rational characters of $G_L$. Evaluation defines a homomorphism
$$
 G(L)\longrightarrow \operatorname{Hom}(X,L^\times).
$$
The argument of a character is transported to a rational point of the base change. `evaluation_galois` expresses the resulting action as $(\sigma a)(x)=\sigma(a(\sigma^{-1}x))$ by compatibility of the point comparison with conjugation and the Galois formula for character evaluation. This formula itself works for any field extension.

For an affine group scheme locally of finite type and of multiplicative type, `evaluation_bijective` proves bijectivity. Apply the intermediate field description of points to the top intermediate field. Extension from this field onto $L$ has a section, hence is surjective on points. Characters of $X$ automatically satisfy the equivariance condition there, since every automorphism fixing the top field is the identity. This gives surjectivity, and injectivity follows by choosing preimages in the top field and using injectivity in that description. No freeness of $X$ is needed.
