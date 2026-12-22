# Rational lifts of simultaneous fixed Lie residues: proof

`Langlands.Endoscopy.Weighted.Facet.liftGradeStatement` proves
`Facet.LiftGradeStatement` from [FacetDescent](FacetDescent.md) in the same
universes and with no hypothesis beyond those of the statement: for a chart
`C` realizing a transport `t`, any tame coordinates `f : C.Coordinates`, any
position `v` with `t.Position v` and any depth `d`, every element `z` of
`t.grade v d` equals `f.leading v d X` for a vector `X` of the rational
lattice `f.lattice v d`.

Notation: $p=\operatorname{char}k$, $\Omega$ is `SeparableClosure F`,
$\mathcal G=\operatorname{Gal}(\Omega/F)$ with its Krull topology, $T$ is
`B.tameField`, $\bar k$ is `AlgebraicClosure k` and $\gamma(g)$ is
`B.residueAut g`. The Galois group acts on the geometric Lie algebra of
`C.G` through the scoped instance `GeometricLie.coefficient`,
$g\cdot x=$ `lieKernelMapLinear C.G g x`; this map is additive and
$g$-semilinear (`coefficient_smul_add`, `coefficient_smul_sum`,
`coefficient_smul_smul`).

The proof is an averaging argument. A lift of $z$ with coordinates in $T$ is
fixed by an open subgroup of $\mathcal G$. Its average over the finite
quotient by an open normal subgroup $N$, after multiplication by a degree
zero scalar $\lambda$ whose residue conjugates over $\mathcal G/N$ add up to
$1$, is a $\mathcal G$-fixed vector with the same leading terms, and Galois
descent of Lie vectors makes it rational.

## Multiplicativity of graded reduction

* `TameFrame.power_add_of_tame_sum`: the chosen powers of the roots of the uniformizer
  satisfy $\pi^{r+s}=\pi^r\pi^s$ for tame $r,s,r+s$. All three are rewritten
  as integral powers of the root of index $\operatorname{den}r\cdot
  \operatorname{den}s$ (`TameFrame.power_eq_root_zpow_num_mul`, from
  `B.compatible`), and the exponents agree.
* `TameGrading.mulPiece` multiplies an element of the piece $r$ and one of
  the piece $s$ into the piece $r+s$ (`mul_mem_piece`).
* `TameGrading.reduce_mulPiece`: the reduction at $r+s$ of a product is the
  product of the reductions. If $r$ or $s$ is untame, its reduction is zero
  (`reduce_of_untame`) and the product lies strictly above $r+s$, so both
  sides vanish. Otherwise $r+s$ is tame, and by `TameGrading.reduce_eq`
  each reduction is the residue of $x/\pi^r$; the identity
  $xy/\pi^{r+s}=(x/\pi^r)(y/\pi^s)$ from `power_add_of_tame_sum` concludes.

## The image of inertia has order prime to $p$

* `tameCharInv p e` is an inverse of $p$ modulo $e$, and
  `tameRootsCharRoot` takes the $p$-th root
  $z_e\mapsto z_e^{\,p^{-1}\bmod e}$ of a compatible system of roots of
  unity of orders prime to $p$.
* `TameFrame.pow_apply_root_of_mem_inertia`: an inertia element $h$ moves
  $\pi_e$ by its root ratio $u_e(h)$, which $h$ fixes, so
  $h^n(\pi_e)=u_e(h)^n\pi_e$.
* `TameFrame.exists_inertia_charRoot`: for $g$ in inertia, the residues of
  the root ratios of $g$ form a compatible system. The tame operator with
  trivial residue action and the $p$-th root of that system is realized by
  some $\sigma$ (`B.exists_realizes`); a lift $h$ of $\sigma$ lies in inertia
  (`residueAut_eq_one_iff`), and $u_e(h)^p=u_e(g)$ because both are roots of
  unity of order prime to $p$ with the same residue (`eq_of_residue_eq`).
  Hence $g^{-1}h^p$ fixes every $\pi_e$ and the unramified part, so it lies
  in the fixing group of $T$ (`mem_fixingSubgroup_tameField`).
* `TameFrame.not_dvd_card_inertia_map`: let $N$ be normal of finite index
  and contain the fixing group of $T$, and let $J$ be the image of inertia
  in $\mathcal G/N$. By the previous item, $y\mapsto y^p$ is surjective on the
  finite group $J$, hence injective, so $J$ has no element of order $p$, and
  Cauchy's theorem (`exists_prime_orderOf_dvd_card'`) gives
  $p\nmid|J|$.

## A residue scalar with conjugate sum one

* `exists_sum_algEquiv_eq_one` (Dedekind independence): let a finite group
  act on a field $L$ through $\psi$ by automorphisms, with $|\ker\psi|\neq0$
  in $L$. If every orbit sum $S(c)=\sum_q\psi(q)c$ vanished, grouping the
  terms by the distinct automorphisms would give a vanishing linear
  combination of distinct characters whose coefficient at the identity is
  $|\ker\psi|$, contradicting `linearIndependent_monoidHom`. So
  $S(c_0)\neq0$ for some $c_0$; $S(c_0)$ is invariant, and
  $c=c_0/S(c_0)$ has $S(c)=1$.
* `TameFrame.residueAut_extensionIntegersResidue` rewrites $\gamma(g)$ on
  elements coming from the residue field $\kappa'$ of $\Omega$ through the
  residue map `residueHom F Ω`.
* `TameFrame.exists_residueAut_average`: let $N$ be open, normal, of finite
  index and contain the fixing group of $T$. The image $H$ of $N$ in
  $\operatorname{Gal}(\kappa'/\kappa)$ is open and normal
  (`residueHom_isOpenMap`, `residueHom_surjective`); its fixed field $l$ is
  finite Galois over $\kappa$ (`InfiniteGalois`). Restriction gives
  $\psi:\mathcal G/N\to\operatorname{Gal}(l/\kappa)$. An element of
  $\ker\psi$ has a representative whose residue automorphism lies in $H$,
  so the kernel lies in the image of inertia and its order is prime to
  $p$, hence nonzero in $l$. Dedekind independence gives $c_1\in l$ with
  $\sum_q\psi(q)c_1=1$, and its image $c\in\bar k$ satisfies
  $\gamma(n)c=c$ for $n\in N$ and $\sum_{q\in\mathcal G/N}
  \gamma(\operatorname{out}q)\,c=1$.

`TameOperator.onGrade_mul` and `TameOperator.onGrade_zero` record that the
action of a tame operator on the graded line is $\gamma$-semilinear and is
$\gamma$ itself in degree $0$.

## Leading terms of tame coordinates

`HasLead P r x y` says that $x\in T$ lies in the piece $r$ with reduction
$y$. It is stable under addition (`HasLead.add`), multiplication with
addition of depths (`HasLead.mul`, by `reduce_mulPiece`), equality of
depths (`HasLead.congr_depth`) and the action of a $\sigma$ realizing a
tame operator $\tau$, which replaces $y$ by $\tau$ acting on $y$
(`HasLead.map`, by `TameGrading.reduce_onPiece` and `tameEquivariance`).

`Leads P v d z c w` says that each toral coordinate $w_1(\chi)$ leads at
depth $d$ with $c\,z_1(\chi)$ and each root coordinate $w_2(a)$ leads at
`rootDepth v d a` with $c\,z_2(a)$. The pairs $(c,w)$ with this property
form the additive submonoid `leadSet P v d z`. Multiplying all coordinates
by $l$ with `HasLead P 0 l c'` multiplies the scalar by $c'$
(`Leads.scale`).

`exists_leads_one`: every $z$ in `t.grade v d` has coordinates $w$ with
`Leads P v d z 1 w`. At an untame depth the corresponding coordinate of
$z$ is zero by the first two conditions of `Transport.grade` and is lifted
by $0$; at a tame depth `sectionAt` lifts it (`HasLead.exists_lift`). The
toral part must be additive in the character: since `D.X` is a free
$\mathbb Z$-module and the reduction of the piece $d$ is a surjective
additive map, `Module.projective_lifting_property` lifts $z_1$
(`exists_toral_lift`).

## Geometric vectors with tame coordinates

`Chart.tameVector C w` is `C.expand (B.geometricPoint w.1, fun a => (w.2 a).val)`,
additive in $w$; `Chart.tameVector_scale` turns scaling of the coordinates
by $l\in T$ into scalar multiplication by $l$.
`Chart.expand_split` separates the toral and root parts, and
`Chart.expand_zero_left` is `Chart.roots`, the expansion of the root part as
$\sum_a x_a\,$`C.root a`.

`isOpen_stabilizer`: the finite natural coordinates
`Lie.finiteCoordinates` identify the geometric Lie algebra with $\Omega^n$
compatibly with every $g$ (`naturality`). The stabilizer of a vector
contains the fixing group of the finite extension of $F$ generated by its
$n$ coordinates, which is open (`IntermediateField.fixingSubgroup_isOpen`),
so it is open (`Subgroup.isOpen_mono`).

## Transport of tame vectors

`exists_operator`: every $g\in\mathcal G$ restricts to an automorphism
$\sigma$ of $T$ (`TameFrame.normal_tameField`); the unique tame operator
$\tau$ realizing $\sigma$ (`TameFrame.existsUnique_operator`) has residue
action $\gamma(g)$ (`TameFrame.realizes_iff`), and $\tau$ is realized by
$g$ in the sense of `TameOperator.RealizedBy`.

`Chart.Realizes.transport`: if `Leads P v d z c w`, then
$g\cdot$`C.tameVector w` equals `C.tameVector w'` with
`Leads P v d z (B.residueAut g c) w'`. Here
$w_1'=\sigma\circ w_1\circ$`(t.weight τ).symm`, by `Realizes.tangent` and
the definition of `changePoint`. `Realizes.multiplier` gives $m_a$ in the
piece `t.shift τ a`, with reduction `t.residue τ a`, such that
$g\cdot$`C.root a` $=m_a\,$`C.root (t.index τ a)`; semilinearity and
reindexing the root sum along `t.index τ` give
$w_2'(\text{index}\,a)=\sigma(w_2(a))\,m_a$. For the leading terms:

* at $\chi=$`t.weight τ χ'`, the reduction of $\sigma(w_1(\chi'))$ is
  $\tau$ acting on $c\,z_1(\chi')$, that is
  $\gamma(g)(c)\,z_1(\chi)$ by `onGrade_mul` and the third condition of
  `Transport.grade`;
* `t.Position v` gives `rootDepth v d a + t.shift τ a =
  rootDepth v d (t.index τ a)`, and the reduction of
  $\sigma(w_2(a))\,m_a$ is $\tau$ acting on $c\,z_2(a)$ times
  `t.residue τ a`, that is $\gamma(g)(c)\,z_2(\text{index}\,a)$ by the
  fourth condition.

`Chart.Realizes.smul_tameVector_of_fixing`: an element $g$ fixing $T$
pointwise fixes every `C.tameVector w`. It fixes the root part by
`Realizes.tame` and because the coefficients lie in $T$. The operator
realizing the identity of $T$ is realized both by $g$ and by $1$, and
`Realizes.tangent` for the two gives the same toral vector, since $g$
fixes the $T$-valued toral coordinates.

## Averaging and descent

`liftGradeStatement` proceeds as follows.

1. `exists_leads_one` gives $w$ with leading terms $z$; let $S$ be the
   stabilizer of $u=$ `C.tameVector w`. It is open (`isOpen_stabilizer`)
   and contains the fixing group of $T$
   (`smul_tameVector_of_fixing`).
2. Let $N$ be the normal core of $S$. As $\mathcal G$ is compact, $S$ has
   finite index and is closed, so $N$ is closed of finite index, hence open
   (`isOpen_normalCore`). The fixing group of $T$ is normal
   (`fixingSubgroup_tameField_normal`, using the normality of $T$), so it
   lies in $N$ (`Subgroup.normal_le_normalCore`).
3. `exists_residueAut_average` gives $c$, and $\lambda=$
   `P.sectionAt 0 h0 c` lies in the piece $0$ with reduction $c$. The
   coordinates $w_0=$ `scale λ w` lead with $c$, and
   $y=$ `C.tameVector w₀` $=\lambda u$. Every $n\in N$ fixes $y$: it fixes
   $u$, and it fixes $\lambda$ because $\gamma(n)c=c$
   (`sectionAt_zero_fixed`, by `tameEquivariance` and `onGrade_zero`).
4. For each $q\in\mathcal G/N$, transport gives $W_q$ with
   $\operatorname{out}(q)\cdot y=$ `C.tameVector W_q` and leading scalar
   $\gamma(\operatorname{out}q)c$. Then $W=\sum_qW_q$ leads with
   $\sum_q\gamma(\operatorname{out}q)c=1$ (`leadSet`), and
   `C.tameVector W` $=\sum_q\operatorname{out}(q)\cdot y$.
5. This sum is $\mathcal G$-fixed: for $g\in\mathcal G$,
   $g\operatorname{out}(q)=\operatorname{out}(gq)\,n$ with $n\in N$
   (`QuotientGroup.eq`), and left multiplication by $g$ permutes
   $\mathcal G/N$.
6. `Lie.exists_lieKernelMapLinear_eq_of_fixed` gives a rational Lie vector
   $X$ whose extension is `C.tameVector W`. By `Chart.Coordinates.spec` and
   injectivity of `C.expand` and of $T\to\Omega$, `f.coords X = W`. So $X$
   lies in `f.lattice v d`, and `f.leading v d X = z` coordinatewise.

The origin of the statement is described in [FacetDescent](FacetDescent.md).
