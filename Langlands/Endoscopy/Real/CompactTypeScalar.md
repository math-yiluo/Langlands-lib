# The scalar of π(J⁻¹)T on the minimal U(N)-type

Let $\pi$ be the angular principal series of $G=\mathrm{GL}_N(\mathbb C)$ with integral weights $m$ (module `AngularPrincipalSeries`). Let $\theta(g)=J\,{}^t\bar g^{-1}J^{-1}$, and let $\ell$ be a Whittaker functional. A Whittaker-normalized twisted intertwiner is an operator $T$ with
$$T\,\pi(g)=\pi(\theta g)\,T,\qquad \ell\circ T=\ell .$$
On $U(N)$ we have $\theta(k)=JkJ^{-1}$, so $S=\pi(J^{-1})T$ commutes with $\pi(U(N))$. When the minimal $U(N)$-type occurs once, $S$ acts on it by a scalar $c$. This is the spectral phase in the setting of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4. This module defines $c$ and proves the formal facts about it. It also defines the candidate value $(-i)^{E(m)}$ and checks it against the same constraint.

## The representation

- `angularSubrepresentation N m` is `angularPrincipalSeries N m` as a subrepresentation of the Library's `Whittaker.rightTranslation`. `angularRepresentation N m` is the resulting representation of $G$ on it.
- `angularRepresentation_apply_coe`: as a function, $\pi(g)v$ is `rightTranslate g v`.
- The intertwiner is the Library's structure `Langlands.Endoscopy.WhittakerTwist (complexTwist N) (angularRepresentation N m) ℓ`. Its field `op` is a linear equivalence; `intertwine` is $T\pi(g)=\pi(\theta g)T$; `normalized` is $\ell(Tv)=\ell(v)$. The functional $\ell$ may be taken for any subgroup $U$ and character $\chi$ (`Whittaker.functionals U χ`).

## The scalar

- `ActsOnMinimalTypeBy A f₀ c`: for every $v$ of the principal series lying in `minimalType f₀`, $\pi(J^{-1})(Av)=c\,v$.
- `MinimalTypeMultiplicityOneStatement` (a target, not proved here). For strictly decreasing $m$ and a minimal-type vector $f_0$ (`IsMinimalTypeVector m f₀`), consider a linear map from `minimalType f₀` into the functions on $G$ that
  - takes values in the principal series, and
  - commutes with right translation by $U(N)$.

  The statement is that every such map is a scalar multiple of the inclusion. This is the multiplicity one of the minimal $K$-type (Vogan) together with Schur's lemma.
- `twist_compact_comm` (proved): for $k\in U(N)$,
  $$\pi(J^{-1})\,T\,\pi(k)=\pi(J^{-1})\,\pi(JkJ^{-1})\,T=\pi(k)\,\pi(J^{-1})\,T .$$
  It uses `complexTwist_of_mem_unitaryCompact`.
- `exists_actsOnMinimalTypeBy` (proved): from `MinimalTypeMultiplicityOneStatement` and `StrictAnti m`, for every minimal-type vector $f_0$ and every such $T$ there is a $c$ with `ActsOnMinimalTypeBy T.op f₀ c`. The proof restricts $\pi(J^{-1})T$ to the minimal type and uses `twist_compact_comm`.
- `whittaker_eq_scalar_mul` (proved): if $S$ acts by $c$, then $\ell(v)=c\,\ell(\pi(J)v)$ for $v$ in the minimal type. Indeed $Tv=\pi(J)(cv)$, and $\ell(v)=\ell(Tv)$. So whenever $\ell(\pi(J)v)\neq0$,
  $$c=\frac{\ell(v)}{\ell(\pi(J)v)},$$
  and this ratio does not depend on how $\ell$ is normalized.

## The square of the scalar

- `centralValue_neg_one_pow`: $\prod_i\big((-1)^k\big)^{m_i}=(-1)^{k\sum_i m_i}$.
- `centralValue_neg_one_pow_sq`: the square of this value is $1$.
- `scalar_sq_eq_centralValue` (proved): suppose $S$ acts by $c$ on the minimal type and $\ell(\pi(J)v)\neq0$ for some $v$ in it. Then
  $$c^2=\omega_\pi\big((-1)^{N-1}\big)=(-1)^{(N-1)\sum_i m_i}.$$
  Apply `whittaker_eq_scalar_mul` to $v$ and to $\pi(J)v$, which also lies in the minimal type since $J\in U(N)$. With $\pi(J)^2=\omega$ (`rightTranslate_signedJ_sq`) this gives $c^2\omega=1$. Then $\omega^2=1$ gives $c^2=\omega$.

## The candidate phase

- `phaseExponent m` is $E(m)=\sum_{i<j}(m_i-m_j)$. It is the pairing $\langle m,2\rho^\vee\rangle$ of $m$ with the sum $2\rho^\vee=\sum_{i<j}(e_i-e_j)$ of the positive coroots.
- `spectralPhase m` is $(-i)^{E(m)}$.
- `phaseExponent_eq`: $E(m)=\sum_i(N-1-2i)\,m_i$ (zero-based $i$).
- `even_phaseExponent_sub`: $E(m)\equiv(N-1)\sum_i m_i \pmod 2$.
- `spectralPhase_sq`: $\big((-i)^{E(m)}\big)^2=(-1)^{E(m)}=(-1)^{(N-1)\sum_i m_i}$. This is the value that `scalar_sq_eq_centralValue` forces on $c^2$.

The module `CompactTypePhase` states that $c=(-i)^{E(m)}$ when $\ell$ is the Jacquet integral, and reduces this to rank one. The square identity only fixes $c$ up to sign. The sign depends on the choice of $\psi$: replacing $\psi$ by $\psi^{-1}$ replaces $c$ by $\bar c$.
