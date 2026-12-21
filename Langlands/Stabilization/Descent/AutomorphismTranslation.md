# Central translations of a twisted endoscopic element

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VI.6.3–4, printed p. 708, especially the remark and its proof in VI.6.4.

Let $D$ be a twisted [endoscopic datum](../../Endoscopy/Data/Basic.md)
with twisted element $\tilde s$ in the matrix model. Write $W$ for the
projection group of the $L$-group. The action of $W$ on $Z(\widehat G)$
is conjugation by lifts. The subgroup [fixedG](../Coefficient/Geometry.md)
consists of elements of the dual group commuting with all lifts, including
the kernel of the projection. Thus it represents $Z(\widehat G)^W$,
which is $Z(\widehat G)^{\Gamma_F}$ for the Galois action of VI.6.4.

`AutomorphismTranslationStatement` says there are homomorphisms $l,r$
from the automorphism group `D.aut` to this fixed centre such that
$$
x\tilde s x^{-1}=l(x)\tilde s=\tilde s r(x)
$$
for every automorphism $x$. There is no ellipticity hypothesis. The
right coset is the assertion of VI.6.4, and the proof there computes
the left factor. They need not be the same element, since $\tilde s$
acts on the centre by the twist. Recording the factors as homomorphisms
uses that automorphisms lie in $\widehat G$ and hence centralize the
factors. The matrix formulation allows any $W$ for which the given
endoscopic datum is defined. Applied to a Levi it gives the stability of
the central coset used in VI.6.3.
