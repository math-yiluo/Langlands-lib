# Spherical rank one from a fixed infinite factor

The reduction concerns the spherical Whittaker coefficient on archimedean
compact-finite vectors. Its motivation is the factorization of the global
Whittaker functional in Kazhdan and Patterson, *Metaplectic forms*, §II.2,
p. 126. The comparison below is an algebraic way to use information about
finite restrictions while allowing arbitrary translation at infinity.

## Comparing two systems of coefficients

For a complex vector space $Y$, a group $E$, a subgroup $H$ and $e\in E$,
`coefficientOnRightCoset` takes a linear family $A:Y\to\mathbb C^E$ to
the family $Y\to\mathbb C^H$ given by $y\mapsto(x\mapsto A(y)(xe))$.
This is pullback along the parametrization $x\mapsto xe$ of the right
coset $He$. At $e=1$ it is ordinary restriction to $H$ by
`coefficientOnRightCoset_one`.

Let $Y=\bigotimes_i V_i$ be a finite tensor product of irreducible complex
representations $\rho_i$ of groups $G_i$ with scalar self-intertwiners. In a
group $E$ fix a subgroup $H$ and homomorphisms $j_i:G_i\to E$ landing in
$H$, with the images for distinct indices commuting. Suppose two linear maps
$A,B:Y\to\mathbb C^E$ intertwine each slot action with right translation via
$j_i$. Let $e$ commute with all the images. Assume that for each $y\in Y$
there exists $z\in Y$ such that
$$ A(y)(xe)=B(z)(x)\qquad(x\in H). $$
Then `exists_eq_mul_of_match_on_subgroup` gives a scalar $c$ with
$A(y)(e)=cB(y)(1)$ for every $y$.

Indeed, the two restrictions $F(y)(x)=A(y)(xe)$ and $F_0(y)(x)=B(y)(x)$ for $x\in H$
are joint intertwiners into the functions on $H$. Commutation with $e$ gives
the intertwining relation for $F$. The commuting local translations on $H$
allow `TensorIsotypy.jointEval_injective` to be applied. If $Y$ has a nonzero
vector $y$, choose one and a matching $z$. Injectivity gives
$$ y\otimes F=z\otimes F_0. $$
Apply a linear functional $\ell$ taking $y$ to one in the first factor to
obtain $F=\ell(z)F_0$. Evaluation at the identity gives the result. If $Y$
has no nonzero vector, the zero scalar suffices.

## Application to exceptional residues

`kpThetaSphericalWhittakerRankOneKFiniteProperties_of_infiniteFactor` takes
as inputs uniform bounds for exceptional residues and the two properties from
`KPThetaWhittakerInfiniteFactorStatement`. Fix the exceptional data, the set
$S$, the realizations $R$ at $S$ and the character $\psi$. The replacement
property supplies a common infinite factor $a$. The image property gives a
single intertwiner $T_0$ from the tensor $Y$ of these realizations to the
residual span, covering the residues of all spherical sections with factor
$a$. Choose the dual vector
$$ L(y)=W_\psi(T_0y)(1). $$

To see linearity, `mem_kpArchimedeanFiniteEisensteinSections` identifies the
section submodule with the set used by `translatedWhittakerLimit`. That
theorem gives continuity and rational invariance for each residue. The functions
with these properties form a submodule containing the residual span, so the
addition and scaling laws for the coefficient apply on this span.

For any intertwiner $T$ in the spherical rank assertion, apply the comparison
with $A(y)=W_\psi(Ty)$, $B(y)=W_\psi(T_0y)$ and $H$ the finite cover. The
local representations are irreducible and have scalar self-intertwiners by
`KPFinitePlaceRealization.isIrreducible_rep` and
`KPFinitePlaceRealization.exists_eq_smul_id`. The local embeddings land in
$H$ since their projections at infinity are trivial. They commute at distinct
places, and the prescribed coordinate condition on $e$ makes it commute with
all of them. The coefficient commutes with right translation, giving both
intertwining relations. For each $y$, apply replacement to $Ty$ and $e$ and
then use the image property to write the resulting residue as $T_0z$. This
is exactly the matching condition on $H$. Thus the scalar may depend on $T$
and $e$, whereas $L$ is common to all of them.
