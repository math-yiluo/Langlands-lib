# Transport of derived cross products

The cap action in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.6–7.4.9 and Proposition 7.7.4 motivates comparing stalk operations after a change of base. This module derives a criterion for transporting `CapDerived.product` from two comparisons on cochain models.

Work with the Grothendieck abelian braided closed monoidal categories, additive tensor products and functorial flat resolutions used for `CapDerived.product`. Let $F:C\to D$ be additive, homology preserving and strong monoidal, preserving the coproducts in the total complex of a tensor product. Let $G$ be a lax monoidal functor between the derived categories. Write $Q$ for localization and $FP$ for termwise application. Suppose given natural isomorphisms

$$e_P:G(QP)\simeq Q(FP),\qquad \tau_m(A):F(H^m A)\simeq H^m(GA).$$

`compareModel` follows the second isomorphism on $QP$ by cohomology of the first. `ComparesHomology` says that identifying derived cohomology with cochain cohomology and applying the canonical exact-functor comparison gives $F$ of the original cohomology identification. With this condition, `map_representative` transports the product on models. The proof postcomposes with cohomology comparisons, uses naturality for the tensor map of complexes and applies `CapCycles.map_product`.

`map_product` additionally requires the tensor comparison of $G$ on $QP,QK$, followed by $G$ of the tensor comparison of $Q$ and by $e_{P\otimes K}$, to agree with applying $e_P,e_K$ first, followed by the tensor comparison of $Q$ and localization of the tensor comparison on complexes. The conclusion for $i+j=n$ identifies the following two maps from $F(H^i A)\otimes F(H^j B)$ to $H^n(G(A\otimes B))$.

* Apply $\tau_i,\tau_j$, take the derived cross product and apply cohomology to the tensor comparison of $G$.
* Apply the tensor comparison of $F$, apply $F$ to the original derived cross product and then apply $\tau_n$.

To prove this, choose isomorphisms $A\simeq QP$ and $B\simeq QK$ with $P$ K-flat. The map $QP\otimes QK\to Q(P\otimes K)$ is then invertible by the K-flat comparison on the homotopy category. Postcompose both maps with cohomology of the resulting isomorphism to $Q(F(P\otimes K))$. Naturality and the tensor comparison square reduce the result to the computation of the cross products against these models. Apply `CapDerived.computes` on both sides and `map_representative` to finish. This criterion does not require either original object to come with a flat representative.
