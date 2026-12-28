# Global rigid duality for connected reductive groups

`ReductiveDualityStatement` states Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, Theorem 3.8.1 (p. 58). Fix a number field, embeddings determining the distinguished lifts of its places, an admissible tower, the canonical band class and an extension representing that class.

The theorem asserts the existence of a natural family of bijections
\[
  \bar Y[V_{\bar F},\dot V]_{0,+,\mathrm{tor}}(Z\to G)
    \longrightarrow H^1_{\mathrm{sc}}(P_{\dot V}\to\mathcal E_{\dot V},Z\to G).
\]
The left side uses cocharacters modulo coroots with the norm condition at finite level. The right side identifies rigid classes differing by a cocycle from the twisted simply connected cover. Naturality is tested on all representatives of this quotient. `ExtendsTorus` requires compatibility along every map from a torus pair. The torus family is included with the ordinary Tate–Nakayama and band normalizations of Theorem 3.7.3, which characterize it by that theorem.

`Localizes` asserts commutativity with the local bijection at each place, for every canonical system of local extensions and compatible localizing map. Its target uses the base-changed reductive pair. The product of the local bijections on families trivial almost everywhere is `reductiveSumEquiv`. The componentwise condition gives the square with this target by `ReductiveFamily.Localizes.total_apply` and `ReductiveFamily.Localizes.finite_support`.

The other conjunct asserts exactness of the cocharacter row at the direct sum for every valid pair and compatible choice of maximal tori. Thus the image there is the kernel of the sum into the torsion of $\bar Y_+$. The image question for the original pointed sets is Corollary 3.8.2.
