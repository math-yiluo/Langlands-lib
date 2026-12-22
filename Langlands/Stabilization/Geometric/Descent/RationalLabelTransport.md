# Transporting a lift and its unipotent label

In *A stable trace formula I. Local and global expansions*, §2, pp. 27–30, the stabilizers in (2.4) and (2.6) refer to a unipotent coordinate and to a whole class respectively. The component ratio of *A stable trace formula II. Global descent formulas*, §1, p. 13 concerns the semisimple coordinate. This module develops its restriction to labels, for an arbitrary action on the label set.

Let $q:G\to Q$ be a central quotient by an induced torus $i:Z\to G$ in characteristic zero, $x\in G(F)$ and $y=q(x)$. Let $C,D$ be the quotients of the rational points of the full centralizers of $x,y$ by their respective neutral points. Write $e:C\to D$ for `liftComponentMap`. The relation `ProjectsTo` associates $g\in G(F)$ to $d\in D$ if $q(g)$ is in the full centralizer of $y$ and has component $d$. This component is unique, every $d$ has a lift, and conjugators in the centralizer of $x$ give the map $e$. These facts use a closed immersion, surjectivity for an induced kernel and the defining square of the centralizer map.

For a permutation representation $\rho$ of $D$, `TransportsLabel` requires a rational $g$ projecting to $d$ with
$$
 g^{-1}xg=i(z)x,\qquad \rho(d)a=b.
$$
Thus conjugation by $g$ takes the translated lift back to $x$ while taking $a$ to $b$. This is a relation on labels. Using it for actual unipotent conjugacy classes requires compatibility of the representation with those classes.

Assuming `RationalComponentRatioStatement`, `displacement` is the homomorphism $\delta:D\to Z(F)$ of that statement. The commutator identity and injectivity of $i$ convert the displayed first equation into $\delta(d)=z$. Conversely one lifts any such $d$. For $z=1$ the relation therefore reduces to the $C$-orbit relation by exactness. For $a=b$ the central translations are exactly $\delta(D_a)$, and `labelStabilizer_card` gives $|C_a|\,|\delta(D_a)|=|D_a|$ by restriction of the component sequence.
