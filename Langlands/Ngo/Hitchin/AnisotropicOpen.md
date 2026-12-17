# The anisotropic open on the regular Hitchin base

`AnisotropicOpenStatement` formulates the first assertion of Ngô, *Le
lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS 111,
2010), §6.1, p. 104, using the comparisons of §4.10.5 (p. 73), §5.4.7
(p. 97) and Corollary 5.5.4 (p. 99).

Let $D$ be the generically regular locus `regularBase` of a parameter
family $a_0$ on a smooth curve $X_0$ and $c$ its restriction. For a
geometric point $s$ of $D$, `componentsAt` takes the components of
torsors on the geometric curve with group obtained by specializing the
centralizer along $c$ at $s$. The equivalence relation uses chains of
connected families. `IsAnisotropicOpen` requires membership in an open
to agree at **every** geometric point with `Anisotropic`, finiteness of
this component set for the full centralizer $J_0$.

The hypotheses used to construct the open are as follows.

* Finiteness for $J_0$ is equivalent to finiteness for a second model
  $J'_0$ at each geometric point. In the application $J'_0$ is the neutral
  model, and the comparison comes from the surjection with finite kernel
  of §4.10.
* A regular parameter base over an algebraically closed field maps
  integrally and surjectively to $D$. The intended map $r$ is extension
  to an algebraic closure. The parameter scheme over this field is locally
  of finite type, the curve is smooth, and the toral map is surjective
  and étale over the specified regular open.
* For each rational mark $x$, the pointed scheme above this base has a
  finite frontier stratification and monotone pairs $(I_i,W_i)$ of
  subgroups of a finite group acting on a finite free lattice $M$.
  `NeutralStalkComparison` identifies the underlying set of the stalk
  of `neutralComponentSheaf` with the components for $J'_0$ at the
  composite geometric point under $r\circ p_x$, where $p_x$ forgets the
  lift at the mark. This is the part of the sheaf comparison needed
  here, including transport to the original family.

There is a unique open of $D$ satisfying `IsAnisotropicOpen`. Its inverse
image on each pointed scheme has the induced stratification on exactly
the indices with $M^{W_i}=0$. The neutral stalk presentation gives the
coinvariants by $W_i$, so the integral fixed-vector test works without a
condition on the characteristic. To compare two geometric points with
the same image in $D$, one can lift both through a single underlying
point of a pointed scheme. The residue field extension there is algebraic
because $p_x$ is étale and $r$ is integral.
