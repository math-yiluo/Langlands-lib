# Identifying a conjugated torus by its projected coroots

Let $K/F$ be a field extension. Fix a choice `a` of maximal torus $T$ and
simply connected derived cover $\pi$ with affine source, a pinning `d` of the
cover over $K$ with torus $S$, and a point $h$ of the cover over $K$.
For a family of cocharacters $\nu_i$ of $T_K$ indexed by the roots of `d`,
`CorootImages a d h ν` asks for the following identities for every $t\in K^\times$
inside the ambient group, using the respective torus inclusions.

$$\pi(h\alpha_i^\vee(t)h^{-1})=\nu_i(t).$$

This criterion is derived for use with splitting factors. It only requires
comparing values after projection to the ambient group.

* If $K$ is algebraically closed, `conjugator` gives an isomorphism
  $e:S\simeq T_{\rm sc,K}$ induced by conjugation by $h$. Indeed, each
  conjugated coroot value lies in the inverse image of $T$. The coroots span
  the cocharacter lattice by simple connectedness, and cocharacter values
  generate the points of the split torus. The resulting containment on points
  between maximal tori gives the isomorphism.
* For any such conjugating isomorphism, `point` identifies the projected values
  of the transported coroots in $T_K$ by injectivity of its inclusion.
* If $K$ is infinite and a character $\chi$ of $T_K$ satisfies
  $\langle\chi,\nu_i\rangle=\langle\alpha_j,\alpha_i^\vee\rangle$ for all
  $i$, `root` identifies its pullback to $T_{\rm sc,K}$ with the transport of
  $\alpha_j$ along $e$. Equality of values gives equality of the pairings over
  the infinite field. Linear extension from the coroots and perfectness then
  identify the characters after pullback by $e$.
