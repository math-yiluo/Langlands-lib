# Recovering roots from the pairing on one rational image

`OrdinaryRootRecovery.carriesRoots` uses a rational image in the quasi-split group $S$ to recover the pullback of roots under the pinned cocharacter identification $\ell$. The existence of the corresponding **coroot** comes from `Weil.RootCorrespondence.exists_coroot_eq`, applied to the positive compatibility of the dual tori in `C.dualS`. To obtain the full root at that same index, one needs its values on every cocharacter, including directions outside the coroot span.

Write $X$ and $Y$ for the character and cocharacter lattices of a root datum. In $\operatorname{Hom}(X,K)$ write $v_y$ for the functional $\chi\mapsto\langle\chi,y\rangle$. For a root $\alpha$ with coroot $c$, the reflection acts by
$$
U\circ s_\alpha=U-U(\alpha)v_c.
$$
It sends $v_c$ to $-v_c$. Applying invariance of a bilinear form $B$ to the pair $(v_c,U)$ gives `root_formula`,
$$
U(\alpha) B(v_c,v_c)=2B(v_c,U).
$$
If $B(v_c,v_c)$ were zero, nondegeneracy in characteristic zero would force $v_c=0$, contradicting $v_c(\alpha)=2$. Hence if the forms agree under transport and the coroot matches, the formula applied to $U=v_y$ gives the same integer root pairing on each side. The lemma `recover` uses `pairing_transpose` to transport $v_y$ and injectivity of the integer cast to recover this equality in $\mathbb Z$.

It remains to obtain the forms from the hypothesis on kernels. For the given image the Cartan isomorphism furnished by `Compatible` is induced by the rational torus isomorphism. Applying its defining property to the source torus tangent and cancelling the monomorphism into $H$ identifies its value with the differential of the torus map followed by the target inclusion. Thus the two restricted forms agree on rational tangents. `extend_form` uses the scalar extension and adjoint invariance results used in `OrdinaryPairingsProof`. The equality of restrictions extends by testing on the extended coordinate basis in `extend_restriction`.

Finally `pinned_eq` conjugates both tori to their pinned positions. The differential of each conjugating isomorphism is given by the adjoint action. Invariance removes both conjugations. On the pinned tori, the resulting map acts by $\ell$ on cocharacters, so `comp_eq_transpose` identifies its pullback on characters. Surjectivity of toral coordinates gives the desired equality of forms on all character functionals. Weyl invariance follows from `toralForm_weyl`, and `toralForm_nondegenerate_of_adjoint` supplies the required nondegeneracy on the source.

Explicitly, if $\ell^* : X_S \to X_H$ is the [transpose](../../LinearAlgebra/RootDatumTranspose.md), the equality used by `recover` is
$$
B_H(U,V)=B_S(U\circ\ell^*,V\circ\ell^*).
$$
For the coroot pair $c_H,c_S$ with $\ell(c_H)=c_S$, this gives equal nonzero values of the two forms on the corresponding coroot vectors. Cancelling this common factor in the two reflection formulas gives
$\langle\alpha_H,y\rangle=\langle\alpha_S,\ell(y)\rangle$
for every $y\in Y_H$. The rational comparison in this argument only uses an image in $S$. It needs no rational image in the inner form $G$.
