# Proof of the central target of the second parameter map

`descentLocalClass` proves `DescentLocalClassStatement`. It implements the passage to the quotient by $\ker^1$ in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.4, p. 839. This is the target of the second character test of VII.7.9, pp. 899–900.

Central containment gives a lift $k$ of the dual centre into the chart torus. Faithfulness of the matrix embedding makes $k$ multiplicative. It is injective because the centre coordinates give an equivalence. Evaluate the action formula in those coordinates on the chart lift $(r(w),w)$ to see that $k$ intertwines $s(w)$ and $\sigma_w$.

The ambient quotient consists of all $W\to R.T$ modulo `localKernel`. Send a continuous central cocycle $z$ to the class of $k\circ z$. At each place $i$, `local_boundary_iff` compares the two descriptions of a coboundary. A witness for local triviality in the chart lies in the kernel of the projection to the adjoint torus. It therefore represents a central matrix and has a unique preimage under $k$. Equivariance and injectivity give a local coboundary for $z$. Conversely one can apply $k$ to each local coboundary. In centre coordinates the equation is

$$z(f_i(v))=y_i\,s(f_i(v))(y_i)^{-1},$$

where $y_i$ may depend on the place.

A global coboundary restricts to such a coboundary everywhere, so this map descends to `CentralH1`. The kernel test just proved identifies the classes lost in the descent to the ambient group. Writing $\mathrm{loc}$ for the resulting homomorphism and $H$ for its range, the first isomorphism theorem gives

$$H^1(W,Z(\widehat G))/\ker(\mathrm{loc})\simeq H.$$

Faithfulness ensures that any chart representative with the same matrix values yields the same ambient class. The cocycle assertion of `CentralClassStatement` shows that every matrix central cocycle in the chart gives an element of this image.

Finally, take the first projection to be the trivial homomorphism in `DescentEdgesStatement`. Under the continuity assumption on the differential, this supplies the central cocycle property of the matrix obstruction for every lifted cycle. The obstruction is the matrix image of `connecting`, precisely the representative prescribed for $p_2$. Surjectivity of the map from lifted cycles to parameters puts every second parameter in the image just constructed. Restrict its codomain and use injectivity of the subgroup inclusion for uniqueness.
