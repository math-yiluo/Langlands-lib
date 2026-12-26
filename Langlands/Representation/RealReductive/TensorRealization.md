# Tensor realizations of Hilbert representations of finite products

For locally compact groups $G_1,G_2$ with representations $\pi_1,\pi_2$ on Hilbert spaces
$H_1,H_2$, the outer tensor product $\pi_1\otimes\pi_2$ is the representation
$(x,y)\mapsto\pi_1(x)\otimes\pi_2(y)$ of $G_1\times G_2$ on the completed tensor product
$H_1\otimes H_2$ (Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC
Press 2015, §7.3, printed p. 234; Hilbert space tensor products in Appendix 3; source
`folland-2015-abstract-harmonic-analysis-second`). Mathlib has no completed tensor product
of Hilbert spaces, so this module describes such a product by a map on pure tensors.

## The definition

Let $\iota$ be a finite index type, $G_i$ topological groups and $\tau_i$ Hilbert
representations of $G_i$ (`HilbertRepresentation`). Let $\pi$ be a Hilbert representation of
$\prod_i G_i$. A `TensorRealization π τ` is a continuous multilinear map
$\Phi:\prod_i H_{\tau_i}\to H_\pi$ such that

* $\pi(g)\,\Phi(y)=\Phi\bigl((\tau_i(g_i)\,y_i)_i\bigr)$ for all $g$ and $y$ (`map_action`);
* $\langle\Phi(y),\Phi(z)\rangle=\prod_i\langle y_i,z_i\rangle$ (`inner_map`);
* the linear span of the image of $\Phi$ is dense (`dense_span`).

`IsTensorProduct π τ` says that such a realization exists. The second and third conditions
say that $y\mapsto\Phi(y)$ is the universal multilinear map $y\mapsto\bigotimes_i y_i$
followed by a unitary isomorphism $\bigotimes_i H_{\tau_i}\to H_\pi$. The first condition
says that this isomorphism intertwines $\bigotimes_i\tau_i$ with $\pi$. So
`IsTensorProduct π τ` means that $\pi$ is equivalent to the outer tensor product of the
$\tau_i$ by a unitary intertwiner. Folland's representations are unitary. The definition
does not require this, and `isUnitary` derives unitarity of $\pi$ from that of the factors.

## Results

* `eq_top_of_map_mem`: a closed subspace that contains every $\Phi(y)$ is the whole space.
  Hence `ext_map`: two continuous linear maps on $H_\pi$ that agree on pure tensors are
  equal.
* `action_eq_smul`: if every $g_i$ acts on $\tau_i$ by a scalar $c_i$ then $g$ acts on
  $\pi$ by $\prod_i c_i$. Both sides agree on pure tensors by multilinearity.
* `norm_map_sq` and `map_ne_zero`: $\|\Phi(y)\|^2=\prod_i\|y_i\|^2$, so $\Phi(y)\ne0$ when
  every $y_i\ne0$. `nontrivial_factor`: if $H_\pi\ne0$ then every $H_{\tau_i}\ne0$, since
  otherwise $\Phi=0$ and the dense span would be $0$.
* `slice y i` is the continuous linear map $z\mapsto\Phi(y')$, where $y'$ agrees with
  $y$ away from $i$ and has $z$ in the slot $i$. By `slice_action` it intertwines $\tau_i$
  with $\pi$ restricted to the copy `Pi.mulSingle i` of $G_i$. `inner_slice` computes
  $\langle\text{slice}(z),\text{slice}(z')\rangle=\bigl(\prod_{j\ne i}\|y_j\|^2\bigr)
  \langle z,z'\rangle$. Hence by `slice_injective` a slice is injective when every $y_j$ is
  nonzero. `span_slices`: for a fixed slot the images of all slices span the same subspace
  as all pure tensors. This is the algebraic tensor product, which is invariant under
  $\prod_i G_i$.
* `factor_action_eq_smul`: if $H_\pi\ne0$ and an element $h$ of $G_i$ acts on $\pi$ by a
  scalar $c$, then $h$ acts on $\tau_i$ by $c$. Apply an injective slice to
  $\tau_i(h)z$ and to $cz$.
* `isIrreducible_factor`: if $\pi$ is irreducible then every $\tau_i$ is irreducible. This
  is the easy half of Folland, Theorem 7.12 (printed p. 235). Let $W$ be a nonzero closed
  invariant subspace of $H_{\tau_i}$. The closed span $U$ of the pure tensors with slot
  $i$ in $W$ is invariant, and it is nonzero because it contains $\Phi(y)$ with all
  $y_j\ne0$, so $U=H_\pi$. A nonzero $w'\perp W$ gives the nonzero pure tensor with $w'$ in
  slot $i$, and by `inner_map` this tensor is orthogonal to $U$. So $W^\perp=0$, and
  $W=H_{\tau_i}$ since $W$ is closed.
* `isUnitary`: if every $\tau_i$ is unitary then so is $\pi$. For fixed $g$, the set of
  $a$ with $\langle\pi(g)a,\pi(g)b\rangle=\langle a,b\rangle$ is a closed subspace. Take
  $b$ a pure tensor first, then any $b$.

The converse of `isIrreducible_factor` and the existence of tensor realizations of
irreducible representations of products (Folland, Theorem 7.17, printed p. 237, for one
factor of type I) are not proved in this module.
