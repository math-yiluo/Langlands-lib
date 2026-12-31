# Finiteness over a fixed elliptic pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4, printed pp. 1118–1119, (1)–(2) and the following paragraph, fix Haar measures. Fix an elliptic pair $(\tilde R,\tilde\sigma)$, with central character trivial on $A_{\tilde R}$. Equation (1) has the form
\[
 \tilde\pi=c\operatorname{Ind}_{\tilde R}^{\tilde L}(\tilde\sigma_\nu),
 \qquad \nu\in i\mathcal A^*_{\tilde R}.
\]
`DiscreteInduction` isolates the data used in the converse finiteness argument. `E` is the imaginary parameter space as a real vector space. `L` indexes the finitely many overlying Levi spaces and `D j` the discrete classes with trivial central character on $A_{\tilde L}$. The relation `induced` records (1) up to the scalar. `unique` requires that for a given Levi space and twist this determines the class. No uniqueness of the twist is assumed.

The representation-theoretic inputs come from the discussion of the elliptic triple $(M,\tau,\tilde r)$ and discreteness in IX.8.4, referring to [81], §2.11. They are explicit hypotheses here.

* `central` restricts the twist to `allowed j`, corresponding to $i\mathcal A_{\tilde R}^{\tilde L,*}$. Its inclusion `lift` into the dual of `A j`, the relative split space $\mathcal A_M^{\tilde L}$, is injective. We suppress the factor $i$ on real linear forms.
* `W j` indexes finitely many possible actions $w_\gamma$ of normalizers of $M$. Each has zero fixed space on `A j`. The hypothesis `discrete` uses the consequence of $\tau_\nu\circ\operatorname{ad}\gamma\simeq\tau_\nu\otimes\omega$ that the form $x\mapsto\nu(w_\gamma^{-1}x)-\nu(x)$ is prescribed by the action. This prescribed form is `shift j r`.

`DiscreteInductionStatement` says the set of triples $(\tilde L,\tilde\pi,\nu)$ satisfying the relation is finite. So are the pairs in (2) and the family of affine spaces $H=\nu+i\mathcal A^*_{\tilde L}$, with `direction j` denoting the latter linear space in `E`. The full space belongs to the family if the inducing pair itself occurs at zero with full direction. The assertion does not include existence of the decomposition (1) for arbitrary discrete classes or equivariance of these families.
