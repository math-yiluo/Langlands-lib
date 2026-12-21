# Finite pushouts and genuine characters

Let $K\xrightarrow{i} P\xrightarrow{q} G$ be a central short exact sequence of Hausdorff topological groups. Assume that $K$ is compact abelian, $P$ is locally compact, $i$ is a closed embedding and $q$ is an open quotient map. For $m>0$ and a continuous character $\chi:K\to\mu_m(\mathbb C)$ put

$$P_{\chi,m} = (\mu_m(\mathbb C)\times P) / \{(\chi(k)^{-1},i(k)): k\in K\}.$$

`FinitePushout` uses the quotient topology and the algebraic pushout of `Langlands.GroupTheory.ExtensionCentralPushout`. Write $j(d)=[d,1]$ and $u(p)=[1,p]$. The map $j$ uses the entire group of roots of unity even if the order of $\chi$ is a proper divisor of $m$.

For a set $X$ with an action of $\mathbb C^\times$, `GenuineFunction` and `AntiGenuineFunction` impose $f(j(d)e)=d f(e)$ and $f(j(d)e)=d^{-1} f(e)$ respectively. `CharacterOver` fixes the restriction of a continuous complex character to the indicated kernel. In `GenuineCharacter` the restriction is the standard inclusion $\iota:\mu_m(\mathbb C)\hookrightarrow\mathbb C^\times$.

`FinitePushoutStatement` asserts that the quotient is a locally compact Hausdorff topological group, that $j$ and $[d,p]\mapsto q(p)$ form a central topological short exact sequence with covering projection, and that $u$ is continuous with $u i=j\chi$. Pullback along $u$ gives a bijection from genuine characters to continuous characters of $P$ restricting along $i$ to $\iota\chi$.

## Origin

The construction and transformation laws are those of T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.1 following (2.1.1) and Definition 2.1.4, p. 10. The assertion is a general lemma isolating the pushout step of the fiber description in Corollary 2.2.4(3), p. 14. It does not identify the original extension or its characters with Weil cochains.

Source `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
