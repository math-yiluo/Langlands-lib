# Stability from disconnected packet labels

`Langlands.Endoscopy.Real.PacketStabilityStatement` isolates how an injective, twist-compatible labelling forces stability of a constituent on the normal subgroup. This is a derived implication for the extension argument of Appendix E.1.

## The packet input

Let $A=\{1,a\}$ be a group of order two acting on $G$ by automorphisms $\varphi$. Give $G$ and $A$ topologies and $G\rtimes A$ the product topology. Let $q:C\to A$ be a surjection from a finite abelian group and $\eta$ a character of its kernel. A label is a character $\rho:C\to\mathbb C^\times$ extending $\eta$.

Fix an irreducible Hilbert representation $\pi$ of $G$. For each label let $R_\rho$ be a Hilbert representation of $G\rtimes A$. The predicate `IsSeparatedPacketLift π R` has four requirements.

* Every $R_\rho$ is irreducible and unitary.
* For each $\rho$ there exists a linear isometric embedding $j$ of $\pi$ into $R_\rho|_G$ intertwining the actions of $G$.
* A continuous linear equivalence of $R_\rho$ and $R_\sigma$ intertwining the full actions implies $\rho=\sigma$.
* For every character $\chi$ of $A$, the representation $R_{(\chi\circ q)\rho}$ is continuously equivalent to the twist of $R_\rho$ by $\chi$ pulled back through the component projection.

## Conclusions and rationale

The statement concludes that a linear isometric equivalence $U$ of the space of $\pi$ with itself satisfies

$$U\pi(g)=\pi(\varphi(a)g)U\qquad(g\in G),$$

and that **every** embedding $j$ as above is surjective. The formulation imposes no separate unitarity hypothesis on $\pi$. Unitarity follows from the isometric inclusion into a unitary representation as soon as one label exists.

The reason for the separation hypothesis is that the nontrivial character of $A$ moves every label, by surjectivity of $q$. Thus a sign self-twist of $R_\rho$ would contradict separation. The index-two criterion for irreducible restriction then gives surjectivity, since the image of $j$ is closed, invariant and nonzero. The character extension theorem for a finite abelian group supplies at least one label. Using the resulting surjective isometry, the action of $(1,a)$ transports to the required $U$. In particular the stability hypothesis used in `ExtensionTransportStatement.of_indexTwo` follows in this situation.

## Sources and scope

Kaletha and Mezo, arXiv:2605.06922v1, §5.2, pp. 32–36, (5.2.5) and the paragraphs surrounding Lemma 5.2.5, use containment on restriction and correct their correspondence by a sign. Source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`. The use of simultaneous twists to compare extensions comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197, the argument after (ECR), source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. Realizing the finite component sequence and the normalized packet input in that case requires separate results. The implication itself is insensitive to a fixed simultaneous relabelling by a component character.
