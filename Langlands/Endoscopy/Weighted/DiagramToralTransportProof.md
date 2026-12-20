# Proof of the transport of geometric toral Lie vectors

This module proves `DiagramToralTransportStatement` from
`Langlands.Endoscopy.Weighted.DiagramToralTransport` as the theorem
`diagramToralTransport`. The statement is the differential comparison behind
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4,
pp. 151–152; its conventions are on the paired statement page. The proof below
is the one implemented in Lean. It uses no hypothesis on the characteristic or
on the algebraic closure beyond what the statement quantifies over.

## Setting

Let $g$ be a pinned group with split geometric torus $T_g$ (the torus of
`g.pin.toSplitPinning`), $i:T_g\to M_K$ a homomorphism and
$x\in K\otimes_{\mathbb Z}X_*(T_g)$. For a tangent vector $t$ of a split torus,
`StableToralClassProof.coord t χ` is the $\epsilon$-coefficient of the
character value $\chi(t)$; the sets `diagramTorusImages` and
`stableToralClass` prescribe these coordinates. Two results of
`Langlands.Endoscopy.Weighted.StableToralClassProof` drive the argument: every
toral point is the coordinate vector of a tangent vector
(`StableToralClassProof.exists_coord`), and a tangent vector of a split torus
is determined by its coordinates (`StableToralClassProof.coord_injective`).

## Auxiliary lemmas (namespace `DiagramToralTransportProof`)

- `targetMap_comp`: the map `Lie.targetMap` of dual-number kernels induced by a
  composite of group-scheme homomorphisms is the composite of the induced maps
  (associativity of composition of points).
- `baseChangeCoeffEquiv_symm_eq_sectionOver`: for $h\in M(K)$, the section of
  $M_K$ given by the inverse of `GaloisPointComparison.baseChangeCoeffEquiv`
  equals `GeometricLie.sectionOver K h`. Both are sections whose composite with
  the pullback projection $M_K\to M$ is $h$
  (`baseChangeCoeffEquiv_left`, `AffineWeil.sectionsCoeffEquiv_symm_left`,
  `Lie.affineBaseChangeEquiv_left`).
- `affineBaseChangeEquiv_constantPoint`: the constant point on the coefficient
  test $\operatorname{Spec}K$ of this section is sent back to $h$ by
  `Lie.affineBaseChangeEquiv`. This is the previous lemma combined with
  `GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver`.
- `toralPoint_transport`: let $e:X_*(T_g)\to X_*(T_n)$ be linear and let
  $\psi\in X^*(T_g)$, $\chi\in X^*(T_n)$ satisfy
  $l\circ\psi=e(l)\circ\chi$ in $\operatorname{Hom}(\mathbb G_m,\mathbb G_m)$
  for every cocharacter $l$. Then
  `diagramToralPoint g.datum K x ψ = diagramToralPoint n.datum K ((1 ⊗ e) x) χ`.
  The proof is by induction on the tensor $x$
  (`TensorProduct.inductionOn`). The additive case is linearity. On a pure
  tensor $c\otimes l$ both sides are $c$ times a pairing
  (`DiagramLieCoverLattice.toral_tmul`). The root datum of each pinning pairs
  characters with cocharacters by `latticePairing`
  (the first component of `isRootDatum`), so
  $\langle\psi,l\rangle$ and $\langle\chi,e(l)\rangle$ are the integers
  attached to $l\circ\psi$ and $e(l)\circ\chi$ (`latticePairing_apply`); these
  composites agree by hypothesis.

## The main proof

1. **The common vector.** By `exists_coord` choose a tangent vector $t_0$ of
   $T_g$ whose coordinates are `diagramToralPoint g.datum K x`, and set
   $Z_0$ to be the image of $di(t_0)$ in the dual-number kernel of $M$ over $K$
   under `Lie.kernelBaseChangeEquiv`. Any member of
   `diagramTorusImages g i (diagramToralPoint g.datum K x)` comes from a tangent
   vector with the same coordinates as $t_0$, hence from $t_0$ itself by
   `coord_injective`; so the set is $\{Z_0\}$.
2. **Fix a transport.** Let $n,f,e,N,y$ satisfy `IsDiagramTorusTransport`,
   giving $d:T_g\cong T_n$ with $l\circ d=e(l)$ for all cocharacters $l$, and
   $a\in N$ with
   $f_K\circ j_n\circ d=\operatorname{Int}(ya)\circ i$, where $j_n$ is the
   inclusion of $T_n$ and the inner automorphism is given by the section
   $(\texttt{baseChangeCoeffEquiv})^{-1}(ya)$ of $M_K$.
3. **Nonemptiness.** `exists_coord` for the pinning of $n$ gives a tangent
   vector $t_1$ with coordinates $X=$
   `diagramToralPoint n.datum K ((1 ⊗ e) x)`, so its image lies in $W$.
4. **The rational locus.** Unfolding `stableToralClass` and
   `diagramTorusImages`, both sides of the equivalence say that there is a
   tangent vector $t$ of $T_n$ with coordinates $X$ and a point
   $r\in n(K)$ with $\operatorname{Ad}(r)Y_K$ equal to the image of $dj_n(t)$;
   the proof only regroups the existential quantifiers.
5. **The comparison for each $w\in W$.** Write $w$ as the image of
   $dj_n(t)$ with $t$ of coordinates $X$.
   - *The torus vector.* The vector $d_*(t_0)$ (`Lie.targetMap` of $d$) has, at
     a character $\chi$ of $T_n$, the coordinate of $t_0$ at $d\circ\chi$
     (`Lie.characterValue_comp`), which is
     `diagramToralPoint g.datum K x (d ≫ χ)`. By `toralPoint_transport` with
     $\psi=d\circ\chi$ (the hypothesis is
     $l\circ d\circ\chi=e(l)\circ\chi$) this equals $X(\chi)$, the coordinate of
     $t$. Hence $d_*(t_0)=t$ by `coord_injective`.
   - *The differential.* By `targetMap_comp` and the equality of torus maps,
     $d(f_K)\,dj_n(t)=d(f_K\circ j_n\circ d)(t_0)=d\operatorname{Int}(ya)\,(di(t_0))$.
     Transporting to the kernel of $M$ over $K$,
     `Lie.kernelBaseChangeEquiv_target` identifies $df(w)$ with the left side;
     `Lie.targetMapLinear_innerIso` computes the differential of the inner
     automorphism as the adjoint action of its constant point on $M_K$;
     `Lie.kernelBaseChangeLinearEquiv_adjoint` moves this adjoint action to $M$,
     and `affineBaseChangeEquiv_constantPoint` identifies the conjugating point
     with $ya$. Hence $df(w)=\operatorname{Ad}(ya)Z_0$.
   - *Conclusion.* With the same $a\in N$,
     $\operatorname{Ad}(y^{-1})\,df(w)=\operatorname{Ad}(y^{-1}ya)Z_0=\operatorname{Ad}(a)Z_0$
     (`StableToralClassProof.adjoint_mul_apply`).

## Imports

Besides the statement module, the proof uses
`Langlands.Endoscopy.Weighted.StableToralClassProof` (coordinates of toral
tangent vectors), `Langlands.Endoscopy.Weighted.DiagramLieCoverLattice`
(`toral_tmul`), `Langlands.Endoscopy.Weighted.ToralConjugationProof`
(`affineBaseChangeEquiv_constantPoint_sectionOver`),
`Langlands.GroupScheme.Lie.InnerAdjoint` (`Lie.targetMapLinear_innerIso`) and
`Langlands.GroupScheme.Lie.FieldExtension` (`Lie.kernelBaseChangeEquiv_target`).
