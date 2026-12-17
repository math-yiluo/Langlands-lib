# Absolute entries and the mixed compact alternant

`Langlands.Endoscopy.Real.MixedUnitary.geometric_eq_closed` gives the pointwise reduction on the regular compact chart of `MixedUnitaryAlternant`. It assumes three finite calculations (`ReductionStatement`), the absolute entries for each matching class (`Absolute`) and the individual Harish-Chandra formulas in both blocks (`Individual`). The geometric expression `geometric` uses the Artin orbital factor times a Weyl measure ratio and the two packet sums. Its proposed value for the decreasing image weights $m$ is

$$
 (-i)^{\sum_{j=0}^{N-1}(N-1-2j)m_j}
 (\prod_j z_j)^{N-1}\frac{\det(z_i^{m_j})}{\det(z_i^{2(N-1-j)})}.
$$

This is a geometric calculation in torus coordinates. The bridge applies the three hypotheses by substitution under the finite sum. The explanations below derive the proposed specializations and describe the remaining mathematical inputs. No identification of a spectral operator or application of a real twisted character identity is used.

## One matching class

Let $N=a+b$, with $a,b>0$. Use the ordered product embedding of Mok (2.1.10), embedding characters of angular exponents $e,f$, with the two image parities opposite as in `Datum`. Fix the signed pinning and $\psi_{\mathbb R}(x)=\exp(2\pi i x)$ with trace to $\mathbb C$. Write $z$ here for the eigenvalues of $k$ in **block order** after one shuffle. The real point is $\delta=kJ^{-1}$. Put

$$
 p_j=N-1-2j,\quad j_j=i^{p_j},\quad t_j=z_j/j_j,\qquad
 y_j=t_j^2=(-1)^{N-1}z_j^2.
$$

`FactorStatement` asks for the special unitary diagonalizer $h$ of $J$ with diagonal `jDiag`, for this lift and the regularity of its two blocks, and for the entry reductions below. The eigenvalue multiplicities follow by pairing opposite basis vectors under $J$ and keeping the middle entry for odd $N$. One may rescale a column to arrange determinant one. On $S=h\operatorname{diag}(\mathbb C^\times)^N h^{-1}$ the twist acts by inverse conjugation on each coordinate. With diagonal $k$, conjugating the twisted element by $h$ gives $h k h^{-1}J^{-1}=h\operatorname{diag}(t)h^{-1}$ as its group part. In particular a real representative on the torus is available. The norm coordinates are squares on the unit circles.

## Absolute entries

Use the corrected twisted convention of AGIKMS Appendix F and Kottwitz–Shelstad §§5.4–5.5,

$$
 \Delta_A=\epsilon\,(\Delta_I^{\rm new})^{-1}\Delta_{II}\Delta_{III}^{-1}\Delta_{IV}.
$$

`Entries.artin` uses this order. Keep the original pairings specified in Appendix F, including the Deligne-normalized Langlands pairing in the pieces. Kaletha's description of the pieces for a trivial inner twist supplies the torus diagram and the separation of the two pairings when a real reference lift exists. We use the Artin combination above throughout. The following are the individual evaluations required of that diagram in `Absolute`.

* **Root number.** The virtual module is the pinned character module fixed by the twist minus that of the two quasi-split blocks. On the former, conjugation acts by negative reversal in rank $N$, and on the latter by negative reversal separately in ranks $a,b$. In rank $n$ the invariant dimension is $\lfloor n/2\rfloor$. The trivial and sign root numbers at $1/2$ for this additive character are $1,i$ respectively. Thus `epsilon` is $i^{\lfloor a/2\rfloor+\lfloor b/2\rfloor-\lfloor N/2\rfloor}$. With $q_n=\lfloor n/2\rfloor(n-\lfloor n/2\rfloor)$ this is $(-1)^{q_N+q_a+q_b}i^{ab}$ by the four parity cases.
* **Splitting invariant.** Order the roots by the block coordinates and use $a_\alpha=-i$ and $\chi_\alpha(v)=v/|v|$ on positive restricted roots, with the opposite data on the negatives ($-a_\alpha,\chi_\alpha^{-1}$). All are symmetric of type R1. In the two complex factors take the pinning transport $(h,Jh^{-t}J^{-1})$, fixed by the twist. The first component of its inverse times its Galois conjugate is $\operatorname{diag}(j)J^{-1}$. The pinned long Tits lift is $J$ (the simple lifts have first row $(0,1)$ on their planes). Hence in transported coordinates the Tits term has first component $J^2\operatorname{diag}(j)^{-1}=\operatorname{diag}(j)$. The positive coroot product contributes $(-i)^{p_j}$ there. Each resulting coordinate is one. `splitting` pairs these coordinates with the minus block.
* **Cross roots.** Matching roots inside the blocks cancel. For each $r$ in the first block and $s$ in the second, the norm root is $y_r/y_s$. There is one $\Delta_{II}$ factor per conjugate pair, `rootII` equal to $\chi((y_r/y_s-1)/(-i))$. The two square roots in $\Delta_{IV}$ combine to `rootIV` equal to $|y_r/y_s-1|$. The latter is positive on the whole domain.
* **Torus and orbit pairings.** In the first dual factor over $W_{\mathbb C}$ the principal torus embedding has exponents $p_j$. Indeed each positive root contributes the angular character on its coroot, adding one at its start and subtracting one at its end. For the product torus embedding these exponents are the corresponding within-block values plus $e$ or $f$. Subtraction gives `defect` $d_j=e-b$ on the first block and $f+a$ on the second. Restriction to this factor over $W_{\mathbb C}$ computes the character on $S(\mathbb R)$ by induced-torus reciprocity. The ratio cocycle occurs inverted in the second class of $\Delta_{III}$, hence with **positive** exponent $d_j$ in its reciprocal. The sign of the endoscopic element in the coinvariant dual torus is $(-1)^{d_j}$, from the block signature times the ratio of the central squares $(-1)^{n-1}/(-1)^{N-1}$ for block size $n$. Exactly one block has odd defect.

For any reference lift $u$ with $u_j^2=y_j$, its toral contribution to the reciprocal is $\prod_j u_j^{d_j}$. The relative class in $H^1(\mathbb R,U(1)^N)$ is represented by the real signs $t_j/u_j$ modulo positive norms. The Tate–Nakayama pairing on a minus coordinate is its sign, unchanged by inversion. Thus `invIII` is

$$
 \Delta_{III}^{-1}=\left(\prod_j u_j^{d_j}\right)
       \prod_{d_j\text{ odd}}t_j/u_j = \prod_j t_j^{d_j}.
$$

Changing $u$ leaves this invariant. Changing the rational orbit by changing a sign of $z$ has a genuine effect on the minus block. There is no principal square root or selection of an angular chamber.

## Measures and the character coefficient

Identify the endoscopic centralizer with the fixed torus by the admissible isomorphism and transport Haar measure. Use quotient measures for orbital integrals and transport Haar measure to the twisted coset. In the synchronization of Kaletha–Mezo §§6.5–6.6, $1-\theta$ doubles the real logarithmic radius on each copy of $\mathbb C^\times$ and kills the angle. Transport of the quotient by the circle under this map gives half the radial measure. Taking the next quotient gives twice the angular measure on the space of twisted classes, as does pulling back the endoscopic angle by squaring. The derivative in the fixed-circle coordinates gives `jac` $=2^N$ locally. Each of the $2^N$ rational preimages receives the local contribution at that preimage.

The full twisted Weyl determinant on the quotient by the fixed Lie algebra has a radial factor $2^N$. Off the diagonal, the twist exchanges the two complex root spaces over a restricted root, with product of multipliers $y_r/y_s$. Their determinant for $1-\operatorname{Ad}(\delta)\theta$ is $1-y_r/y_s$. Pair opposite roots and divide by the ordinary endoscopic determinant to get `fullRatio` $=2^N\Delta_{IV}^2$. Equivalently the determinant on the quotient by the entire Cartan Lie algebra omits the radial factor and uses the synchronized class measure. `Entries.pullback` uses the full ratio and the angular derivative, so the multiplier on unnormalized characters is $\Delta_A/\Delta_{IV}^2$. No further factor of the covering degree occurs. Identification of these densities with the analytic transfer of distributions remains separate.

Write $D(x)=\prod_{r<s}(x_r/x_s-x_s/x_r)$ and $D_{AB}$ for the cross part. For $v=t_r/t_s$ the cross contribution to $\Delta_{II}/\Delta_{IV}$ is

$$
 i\frac{v^2-1}{|v^2-1|^2}=\frac{i}{v^{-2}-1}=\frac{-iv}{v-v^{-1}}.
$$

The factors $v$ add $b$ and $-a$ to the two defects. The powers of $-i$ cancel those of $i$ in the second expression for the root number. This yields `localScalar`,

$$
 (-1)^{q_N+q_a+q_b}\frac{\prod_{r\in A}t_r^e\prod_{s\in B}t_s^f}{D_{AB}(t)}.
$$

## Packets and shuffles

For a quasi-split block of size $n$ use a signature basis with the part of size $\lfloor n/2\rfloor$ first. The discrete Harish-Chandra parameter is $l/2$ in decreasing order, with $l_j\equiv n-1\pmod 2$. `Individual` requires the following value on the diagonal with entries $x_j^2$, for unit $x$ of distinct squares. Label a member by the subset $s$ of parameters assigned to the first part. The real Weyl group permutes positions within the two parts. Transport of the positive system to the fixed coordinates gives

$$
 F_s(x^2)=\frac{(-1)^{q_n}}{D(x)}
  \sum_{w(\{0,\dots,\lfloor n/2\rfloor-1\})=s}
    \operatorname{sgn}(w)\prod_i x_i^{l_{w(i)}} .
$$

Here the denominator is the product of the half-root differences, and its alternation gives the permutation sign. The parity of $l$ cancels the change of denominator under every sign change of a lift. `StableStatement` asserts nonvanishing of the denominator and that the sum over `labels` gives `stable`, namely $(-1)^{q_n} A_l(x)/D(x)$. The label fibres partition the determinant expansion. Both packets are used with multiplicity one.

Return to $z$ in original order. For a shuffle $w$ let $t=\operatorname{liftTuple}(z\circ w)$ and $L=(l+e,h+f)$ in block order. Multiplication by the two stable values gives $(-1)^{q_N} A_{l+e}(t_A)A_{h+f}(t_B)/D(t)$. Each root difference changes by $(-1)^{s-r}$ upon dividing coordinates by $j_r,j_s$. There are $q_N$ pairs of opposite index parity, so $D(t)=(-1)^{q_N}\operatorname{sgn}(w)D(z)$. In a block all exponents have the same parity. Consequently every determinant monomial gains the same factor under these divisions, giving together $b(L)=(-i)^{\sum p_j L_j}$. This gives the first identity in `ShuffleStatement` for `term` as $b(L)$ times `minorProduct` divided by $D(z)$.

The signed minors sum to $A_L(z)$ by Laplace expansion. The disjoint parities and strict within-block order give a decreasing rearrangement $m$. Each adjacent interchange while merging swaps opposite parities and changes $\sum p_jL_j$ by twice an odd integer. Thus $b(L)A_L(z)=b(m)A_m(z)$. Finally

$$
 D(z)=\frac{\prod_{r<s}(z_r^2-z_s^2)}{(\prod_j z_j)^{N-1}}
     =\frac{A_{2(N-1,\dots,0)}(z)}{(\prod_j z_j)^{N-1}}.
$$

This accounts for the determinant shift and nonzero denominator. The exponent in $b(m)$ is equivalently $\sum_{r<s}(m_r-m_s)$.

## Scope and sources

The three conjuncts of `ReductionStatement` are open targets. To apply the checked bridge, one also needs the chart and matching result `CompactChartStatement`, identification of the actual pinned diagram and its pairings with the individual `Absolute` entries above, the synchronized measure calculation for the actual orbital integrals, and realization and parametrization of the individual characters with `Individual` on each block. The hypotheses concern individual values before summation. They involve no assumption about the total transfer scalar, stabilization, global comparison, or compact type extraction.

* AGIKMS, arXiv:2410.13504v3, Appendices E.5 and F, especially pp. 201 and 212, and Kottwitz–Shelstad, arXiv:1201.5658v1, §§2 and 5.4–5.5, for the corrected convention and pinning.
* Mok, arXiv:1206.0882v5, (2.1.10) and §2.4, for the two embedding characters. See `MixedUnitaryAlternant` for the parity convention.
* Kaletha, arXiv:2210.02519v2, sections on the normalized transfer factor and the factor without a $z$-pair, for the root entries, toral cocycle and real lift splitting of the pairing. The Whittaker product here follows Appendix F's Artin choice.
* Adams–Kaletha, arXiv:2409.13375v1, “Transfer of orbital integrals” (real root numbers) and “The left hand side” (Harish-Chandra sum). Kaletha–Mezo, arXiv:2605.06922v1, §§6.5–6.6, for synchronization and the Weyl determinant quotient. Only these ingredients motivate the specializations here.
