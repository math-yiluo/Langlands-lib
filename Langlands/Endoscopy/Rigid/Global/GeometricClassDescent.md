# Descent of geometric idèle classes

Let $F$ be a number field, $K=\bar F$ and $B=K\otimes_F\mathbb A_F$. For a
finite extension $E\subset K$, `GeometricAdeles.upClass` is the homomorphism
$$
 C_E=\mathbb A_E^\times/E^\times\longrightarrow B^\times/K^\times
$$
induced by the tensor embedding `upIdele`. This relates the geometric
coefficient group in `GeometricClassCriterion` to the usual idèle classes
of a splitting field in the degree-one comparison of Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
§3.5. The construction and descent proof are consequences of the tensor
model and Galois descent.

The embedding on idèles carries principal idèles to principal units by
compatibility of the adelic tensor equivalence with the $E$-algebra maps.
If an idèle has principal image, the scalar in $K^\times$ defining this
image is fixed by $\operatorname{Gal}(K/E)$, by injectivity of the
principal map. It thus belongs to $E^\times$, proving `upClass_injective`.
For $E/F$ Galois, `upClass_equivariant` identifies the action via restriction
with the action on geometric classes.

The image consists exactly of classes fixed by $\operatorname{Gal}(K/E)$.
The inclusion follows from `upIdele_fixed`. For the converse, the main
step is `exists_fixed_representative`. Take a unit $x\in B^\times$ in the
given class. Choose a basis of $\mathbb A_F$ over $F$ and a coordinate
$\ell$ after scalar extension for which $b=\ell(x)\ne 0$. Then $\ell$ is
$K$-linear and commutes with Galois action. Every automorphism $g$ fixing
the class satisfies $g(x)=d x$ for a scalar $d\in K^\times$. Applying
$\ell$ gives $g(b)=d b$, so $x/b$ is fixed by all these automorphisms.
`exists_upIdele` descends this unit to $E$, giving `exists_upClass`.
