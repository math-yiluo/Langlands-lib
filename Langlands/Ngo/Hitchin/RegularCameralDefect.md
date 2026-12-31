# Picard defect on the generically regular base

`RegularCameralDefectStatement` gives the geometric comparisons of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§4.8.1–4.9.5, pp. 67–70, before passing to the pointed stratification of §5.6. Its inputs are a smooth proper geometrically connected curve of relative dimension one over a field, a reduced root datum in good characteristic, a toral twist with its finite étale splitting torsor and Weyl action, and a line bundle $D$. The group with dilation has a regular cameral evaluation satisfying the root condition. Its line twist $J_0$ is assumed smooth and affine. These are the comparison data for the full regular centralizer. The parameter family may be arbitrary.

For each geometric point of the generically regular base there is a normalized split component marked over the regular open of the curve. For **every** such choice the statement supplies adapted frames and a smooth affine group representing the restriction of scalars of units along the component projection. For each indicated cocharacter basis the corresponding `fixedMap` is the comparison $j$ from the pullback of $J_0$ to the normalized fixed group. It satisfies `CameralPicardDiscs`.

Write $m$ for `cameralDelta` at this point, a numerical invariant of the cameral family. The kernel of extension along $j$ with a chosen trivialization has a smooth representative isomorphic to the product of the local kernels. Its Krull dimension `globalDefect` equals $m$. The indices $i$ run over geometric points of the curve outside the regular open, precisely the finite set where the order $d_i$ of the full root discriminant is positive. The local formula of §§3.7.5–3.8.3 gives $2\delta_i+c_i=d_i$ on all section arcs, where $c_i$ satisfies `IsArcConductor` and $\delta_i$ is the Lie defect. At a bad point $\delta_i$ is also the dimension of the local kernel. Consequently

$$
m=\sum_i\delta_i,\qquad 2m=\sum_i(d_i-c_i)=\#\Phi\deg D-\sum_i c_i .
$$

The last equality is over the integers and counts all roots. These formulas require no finiteness hypothesis on the fixed torus.

Suppose the subgroup of the torus fixed by the component stabilizer is finite and formally unramified, as in Lemma 4.8.4. `ComponentFrame.RegularFrameModels` gives the comparison for arbitrary unframed and framed models at any regular mark. The abelian rank is preserved and the affine rank increases by the character lattice rank $e$. Under `UnframedPicardPremise` and `NeutralNormPropernessPremise`, `ComponentFrame.RegularFrameLevel` identifies $m=d$ with unframed Picard affine rank $d$, and at each regular mark gives a framed model whose affine rank equals $e+d$ exactly for $d=m$. These ranks concern Chevalley decompositions of identity components. The two premises concern representability of the sheaf of classes and properness of the neutral Picard group for the normalized comparison.

This derived form uses existence of a point on the normalized split cover over the nonempty regular open. The tame component comparison and the disc product apply there. Combining their kernel calculation with the support and degree formulas and the regular framing comparison gives a result independent of any chosen chart or stratification.
