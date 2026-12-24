# Frobenius-fixed inertia-graded coordinates lie in the common grade: proof

`Langlands.Endoscopy.Weighted.Facet.frobeniusGradeStatement` proves
`Facet.FrobeniusGradeStatement` from
[FacetFrobeniusDescent](FacetFrobeniusDescent.md) in the same universes and
with no hypothesis beyond those of the statement. Take a chart `C` realizing a
transport `t` (`C.Realizes t`), a position `v` with `t.Position v`, a depth `d`
and residues `z ∈ t.geometricGrade v d` with
`t.frobenius (frobeniusOperator k) z = z`. Then `z ∈ t.grade v d`.

Notation: $\Omega$ is `SeparableClosure F`,
$\mathcal G=\operatorname{Gal}(\Omega/F)$ with its Krull topology, $T$ is
`B.tameField` and $\bar k$ is `AlgebraicClosure k`. For tame coordinates
$w=(w_1,w_2)$, a pair of a toral point of `D` over $T$ and a function `R → T`,
`C.tameVector w` is the geometric Lie vector of `C.G` with these coordinates.
$\mathcal G$ acts on geometric Lie vectors through the scoped instance
`GeometricLie.coefficient`. `HasLead P r x y` (from
[FacetLiftGradeProof](FacetLiftGradeProof.md)) says that $x\in T$ lies in the
filtration piece $r$ and has graded reduction $y$ there. `Leads P v d z 1 w`
says that every coordinate of $w$ has leading term the matching coordinate of
$z$: depth $d$ for the toral coordinates, depth `rootDepth v d a` for the root
coordinate $a$. A vector with this property is a *lift* of $z$.

The proof shows that the elements of $\mathcal G$ that carry lifts of $z$ to
lifts of $z$ form a subgroup. A Galois element in this subgroup realizes only
tame operators whose descent equations $z$ satisfies. The subgroup is open,
because it contains the stabilizer of one lift. It contains the inertia,
because $z$ is in the geometric grade, and it contains a Frobenius lift,
because $z$ is fixed by the Frobenius operator. An open, hence closed, subgroup
that contains the dense set $\{\mathrm{Fr}^n i\}$ is all of $\mathcal G$.
Every tame operator is realized by some Galois element, so $z$ satisfies the
equations of every tame operator.

## Preliminaries

* `HasLead.unique`: the graded reduction of an element at a given depth is
  unique, by `HasLead.reduce_eq`.
* `Chart.tameVector_injective`: `C.tameVector` is injective. Equal vectors
  have equal expansions and `C.expand` is injective, so the coordinates agree
  as elements of $\Omega$, hence in $T$ (`Subtype.val_injective`).
* `FrobeniusGrade.Fixes t v d τ z` is the pair of descent equations of
  `Transport.grade` for a single tame operator $\tau$:
  $z_1(t.\mathrm{weight}\,\tau\,\chi)=\tau.\mathrm{onGrade}\,d\,(z_1\chi)$ for
  every character $\chi$, and
  $z_2(t.\mathrm{index}\,\tau\,a)=t.\mathrm{residue}\,\tau\,a\cdot
  \tau.\mathrm{onGrade}(\mathrm{rootDepth}\,v\,d\,a)(z_2 a)$ for every root
  $a\in R$.

## Lifts and transport

* `FrobeniusGrade.exists_leads`: every $z\in$ `t.geometricGrade v d` has a
  lift. Only the first two conditions of `geometricGrade` are used: the
  toral and root coordinates vanish at untame depths. These are also the first
  two conditions of `grade`. The toral part comes from `exists_toral_lift`
  and the root part from `HasLead.exists_lift`.
* `FrobeniusGrade.transport_leads`: let $g\in\mathcal G$ realize $\tau$
  (`τ.RealizedBy B g`, through some $\sigma\in\operatorname{Gal}(T/F)$ with
  `τ.Realizes B σ` and $\sigma=g$ on $T$), and let $w$ be a lift of $z$.
  Then $g\cdot$`C.tameVector w` $=$ `C.tameVector w'` for tame coordinates
  $w'$. The coordinate of $w'$ at `t.weight τ χ` leads with
  $\tau.\mathrm{onGrade}\,d\,(z_1\chi)$, and its coordinate at
  `t.index τ a` leads with the right-hand side of the root equation of
  $\tau$ at $a$. The argument follows `Chart.Realizes.transport` in
  [FacetLiftGradeProof](FacetLiftGradeProof.md), but for the given operator
  $\tau$ and without assuming $z\in$ `t.grade v d`. The coordinates are
  $w'_1=\sigma\circ w_1\circ(t.\mathrm{weight}\,\tau)^{-1}$ and
  $w'_2(b)=\sigma(w_2(e^{-1}b))\,m(e^{-1}b)$, where $e=$ `t.index τ` and the
  multipliers $m$ come from `hC.multiplier`. The toral part of the vector is
  moved by `hC.tangent`. The root part is moved termwise by
  `coefficient_smul_sum` and `coefficient_smul_smul` with `hm₂`. The leading
  terms come from `HasLead.map` and `HasLead.mul` with the leading terms
  `t.residue τ a` of the multipliers, at the depth
  `rootDepth v d a + t.shift τ a = rootDepth v d (e a)` given by
  `t.Position v`.
* `FrobeniusGrade.fixes_of_smul`: if $g$ realizes $\tau$ and carries a lift
  $w$ of $z$ to a lift $w'$, then `Fixes t v d τ z`. By injectivity of
  `C.tameVector`, $w'$ is the vector of `transport_leads`, so each coordinate
  of $w'$ leads both with the matching coordinate of $z$ and with the
  right-hand side of the equation; `HasLead.unique` equates them.
* `FrobeniusGrade.exists_smul_of_fixes`: conversely, if `Fixes t v d τ z` and
  $g$ realizes $\tau$, then $g$ carries every lift of $z$ to a lift of $z$.
  The vector of `transport_leads` is a lift, because `t.weight τ` and
  `t.index τ` are surjective and the equations rewrite its leading terms into
  those of $z$.

## The subgroup of lift-preserving Galois elements

`FrobeniusGrade.liftGroup hC hv d z` is the set of $g\in\mathcal G$ that carry
every lift of $z$ to a lift of $z$. It contains $1$ and is closed under
products. For inverses, `WeightImage.exists_realizedBy` gives a tame
operator $\tau$ realized by $g^{-1}$. If $g$ carries the lift $w$ to the lift
$w_1$, then $g^{-1}$ carries $w_1$ back to $w$, so `fixes_of_smul` gives
`Fixes t v d τ z`, and `exists_smul_of_fixes` shows that $g^{-1}$ carries
every lift to a lift. `FrobeniusGrade.mem_liftGroup_of_fixes`: a Galois
element realizing an operator whose equations $z$ satisfies lies in
`liftGroup`, by `exists_smul_of_fixes`.

## The main proof

Let $S$ be `liftGroup hC hv d z` and fix a lift $w_0$ of $z$
(`exists_leads`).

1. *Openness.* If $g$ carries $w_0$ to some lift, then $g\in S$: take a tame
   operator realized by $g$ (`WeightImage.exists_realizedBy`) and combine
   `fixes_of_smul` with `mem_liftGroup_of_fixes`. So $S$ contains the
   stabilizer of `C.tameVector w₀`, which is open (`isOpen_stabilizer`), and
   $S$ is open by `Subgroup.isOpen_mono`. Hence $S$ is closed
   (`Subgroup.isClosed_of_isOpen`).
2. *Inertia.* If `B.residueAut g = 1`, let $g$ realize $\tau$. Then
   `TameFrame.realizes_iff` gives $\tau.\gamma=$ `B.residueAut g` $=1$, so
   the last two conditions of `geometricGrade` give `Fixes t v d τ z`, and
   $g\in S$. By `TameFrame.residueAut_eq_one_iff` this covers every element
   of `separableInertia F`.
3. *Frobenius.* Take $\mathrm{Fr}\in\mathcal G$ realizing
   `frobeniusOperator k` (`WeightImage.exists_realizer`). The components of
   the hypothesis `t.frobenius (frobeniusOperator k) z = z`, evaluated at
   `t.weight _ χ` and `t.index _ a`, are the descent equations of
   `frobeniusOperator k`, because its multipliers are $1$
   (`TameOperator.multiplier_eq_one_of_zeta`, its root of unity being $1$).
   So $\mathrm{Fr}\in S$. By `TameFrame.realizes_iff`, `B.residueAut Fr` is
   the arithmetic Frobenius of $\bar k$. By
   `TameFrame.residueAut_eq_arithmetic_iff_absolute` and
   `isFrobeniusLift_of_arithmetic` (from [TameFrobenius](TameFrobenius.md)),
   $\mathrm{Fr}$ is a Frobenius lift for `separableInertia F`
   (`IsFrobeniusLift`).
4. *Density.* $S$ contains every $\mathrm{Fr}^n i$ with $n\in\mathbb N$ and
   $i$ in the inertia, by 2 and 3. This set is dense (the first component of
   `IsFrobeniusLift`), so the closure of $S$, which is $S$ itself, is all of
   $\mathcal G$.
5. *Conclusion.* The first two conditions of `t.grade v d` are those of
   `t.geometricGrade v d`. For any tame operator $\tau$, take $g$ realizing
   it (`WeightImage.exists_realizer`). Since $g\in S$, it carries $w_0$ to a
   lift, and `fixes_of_smul` gives the two descent equations of $\tau$.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
