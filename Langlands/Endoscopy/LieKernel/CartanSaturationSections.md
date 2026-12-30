# Product estimates for images of open sections

The lemma `prod_le_of_sections` converts fibrewise bounds for a relation into a product measure bound. Let $B$ be open in $Z\times X$, with $X$ second countable, and write $B_z=\{x:(z,x)\in B\}$. The measurable structures on $Z$ and $X$ contain the open sets. Give $Z,X,Y$ measures $\rho,\nu,\sigma$ respectively, with $\nu$ and $\sigma$ s-finite. For a relation $R$ from $X$ to $Y$ put
$$
S(V)=\{y:\exists x\in V,\ R(x,y)\}.
$$
Suppose the sections of a set $C\subseteq Z\times Y$ satisfy $C_z\subseteq S(B_z)$ and $\sigma(S(B_z))\le a\nu(B_z)$ for every $z$. Then
$$
(\rho\times\sigma)(C)\le a(\rho\times\nu)(B).
$$
Measure evaluations here include outer measures of arbitrary sets. This formulation accommodates relations given by saturation under a family of automorphisms.

For each member $V$ of a countable basis of $X$ put $U_V=\operatorname{int}\{z:V\subseteq B_z\}$. Form the measurable set
$$
M=\bigcup_V U_V\times\operatorname{toMeasurable}_{\sigma}(S(V)).
$$
For $(z,y)\in C$ choose a witness $x\in B_z$ related to $y$. An open rectangle around $(z,x)$ inside $B$ gives a basis member $V$ containing $x$ with $z\in U_V$. This proves $C\subseteq M$. At fixed $z$, the section of $M$ lies inside the countable union of measurable hulls with $z\in U_V$. By `measure_biUnion_toMeasurable` this union has the same measure as the union of the original $S(V)$, which is contained in $S(B_z)$. Integrating the resulting inequality for the sections of $M$ and $B$ gives the claim.

`preimage_volume` compares an additive Haar measure with another transported through a linear equivalence of finite dimensional spaces over a nonarchimedean local field. Uniqueness of Haar measure supplies a fixed finite factor. The map is a measurable equivalence, so the preimage formula holds for arbitrary subsets.
