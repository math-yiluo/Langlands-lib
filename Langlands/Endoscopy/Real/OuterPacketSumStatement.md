# Comparing the two packet sums on the outer coset

`Langlands.Endoscopy.Real.OuterPacketSumStatement` compares a sum over stable members, with the dual action inside each trace, to the full sum using arbitrary bounded extensions of the original actions. It concerns the representation side of the real character identity.

## The two evaluations

Let $G$ be a topological group and $A=\{1,a\}$ a discrete group of order two acting by continuous automorphisms $\varphi$. Let $q:C\to A$ be a surjection from a finite abelian group and fix $r\in C$ with $q(r)^{-1}=a$. Take a finite family of irreducible unitary Hilbert representations $\pi_k$ of $G$, indexed by $I$. For each $k$ fix a character $\eta_k$ of $\ker q$ and a family $R_{k,\rho}$ of irreducible unitary representations of $G\rtimes A$ indexed by characters $\rho$ extending $\eta_k$. Require `IsSeparatedPacketLift` for each family. This supplies containment of $\pi_k$ on restriction, separation of the labels by equivalence classes and compatibility with character twists. Indices count with their given multiplicities.

Fix $H\le G$ with its Borel measurable structure, a measure $\mu$ on $H$ and a function $f:G\to\mathbb C$ admitting an ordinary trace on $H$ for every $\pi_k$ in the sense of `HasTraceOn`. For a representation $P$ of $G\rtimes A$ write

$$T(P,B)=\int_H f(g) P(g,1) B\,d\mu(g).$$

All traces in the two predicates require vectorwise integrability and a trace-class integrated operator as in `HasTwistedTraceOn`.

* `HasStableCosetSum` means $z$ is the sum over exactly the indices for which $\pi_k$ is unitarily equivalent to its conjugate by $a$. For each such index there is a label $\rho$ giving the summand

  $$\operatorname{tr} T(R_{k,\rho},\rho(r^{-1})^{-1}R_{k,\rho}(1,a)).$$

  This is the action of the pair $((g,a),r^{-1})$ on the tensor with the dual label, identifying the one-dimensional tensor factor with $\mathbb C$. The two entries project to the same component. The scalar inside the trace is $\rho^\vee(r^{-1})$.
* `HasOuterExtensionSum` requires the existence of a family of representations $P_k$ by bounded operators extending the $\pi_k$ on their own spaces. It further requires that **for every** such family one can choose labels $\rho_k$ making $P_k$ continuously equivalent to $R_{k,\rho_k}$ on the whole group, with

  $$z=\sum_{k\in I}\rho_k(r)\operatorname{tr} T(P_k,P_k(1,a)).$$

The statement asserts existence and uniqueness of $z$ for the first predicate and equivalence of the predicates for every $z$. The intended comparison uses stability from separation to identify the summation sets, equivalence of Hilbert actions to transport integrated traces, and $\rho(r^{-1})^{-1}=\rho(r)$ to put the weight outside the trace. Uniqueness of the weighted packet term on each extension fibre accounts for the arbitrary choices.

## Sources and boundaries

* Kaletha and Mezo, arXiv:2605.06922v1, (5.2.5), the sign correction following Lemma 5.2.5, and (6.1.1), pp. 33–38. Source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
* Kaletha, arXiv:2210.02519v2, §7.3 following (7.3.1), pp. 57–58, for the cyclic canonical tensor on the fibre product. Source `kaletha-disconnected-2210-02519-v2`, SHA-256 `8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197, (ECR), especially (5)–(6). Source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

This derived statement compares the sums before any inner-form sign. It uses one coset measure throughout. To apply it to the quasi-split case one must identify the component sequence, the normalized packet and the canonical tensor, justify the trace hypotheses and the measure convention, and supply the equality to the stable character of a transferred test. The comparison alone does not prove endoscopic transfer.
