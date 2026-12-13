# Regular virtual occurrence for Harris triples

`HarrisKottwitzRegularVirtualOccurrenceStatement` is the existence direction
of Lemma 18.1 in the regular division case. The surrounding data are those of
the Harris count. The place `v` provides the geometric residue field. The
period is the given positive \(r\), a multiple of the local reflex degree.

## Hypotheses and conventions

Write \(g,\gamma,\delta\) for the ordinary entries. Under the group map
\(x\mapsto\operatorname{op}(x^{-1})\), acting by right multiplication,
the classical rational and away entries are inverse Frobenius. The
classical twisted operator is \(\Phi x=\sigma(x)\delta^{-1}\). Thus
\(\Phi^r\) acts by the inverse of the ordered ordinary norm
\(\delta\sigma(\delta)\cdots\sigma^{r-1}(\delta)\) on the right.
`VirtualAdmissible` uses `IsEllipticTriple` for real ellipticity and both
geometric conjugacies, and separability of the reduced characteristic
polynomial for regularity. It requires the ordinary multiplier to be
\(c=p^rc_0>0\), with \(c_0\) a prime-local unit. This is condition (1)
on p. 437 after inversion.

* For condition (2) we use the Harris vanishing of the entire obstruction
  group, so every triple character on it is trivial. `TrivialRegularInvariant`
  spells out the sufficient auxiliary vanishing of Inventiones p. 658,
  Lemma 2. In its notation one passes from the rational centralizer torus
  to the norm-one torus over the totally real centre by the injections
  there. Our \(E,K,M=K[g]\) give the real centre, CM centre and maximal
  subfield. `F` is a copy of \(K\) over \(E\) in the algebraic closure,
  and `S` is a compatible copy of \(M\). In the split dual coordinates
  indexed by the embeddings of `S` over `F`, every locally liftable fixed
  class modulo scalars must be scalar. We allow all locally constant
  actions with the required quadratic scalar and permutation restrictions.
  The auxiliary assertion is supplied mathematically by
  `KottwitzGlobal.mem_range_dualTorusScalar_of_isLocallyLiftable` after
  choosing an embedding. This formulation avoids defining a general
  triple invariant. The dual-group comparison and the application to
  polarization differences remain to be proved.
* `HasVirtualLattice` is condition (3) on p. 438, a full finitely generated
  lattice over the integers of the unramified field satisfying
  \(\Lambda\subseteq\Phi\Lambda\). There is no self-duality or Lie
  determinant requirement here.
* `HasVirtualCocharacter` encodes §14's third assumption (pp. 419–420)
  in the unramified chart. Over the splitting field the abelianization
  coordinates are the multiplier and the determinants at the CM embeddings.
  Their cocharacter lattice has coordinates \((m,d_i)\) with
  \(d_i+d_{\bar i}=nm\), from the similitude equation and the special
  linear derived factors. In ordinary coordinates the Hodge representative
  has valuations \((1,n_i)\) with \(n_i=C.\mathrm{hodgeFunction}(i)\).
  The determinant valuations can differ by \(d_{Fi}-d_i\) for an integral
  vector in that lattice, and the multiplier valuation must be one.
  This is equality in the coinvariants, retaining possible torsion.
  Replacing the Frobenius permutation by its inverse gives the same
  subgroup of differences. Both cocharacters change sign on transport
  to the classical convention.

## Construction and missing inputs

1. `HarrisKottwitzRegularVirtualReferenceStatement` depends on the rational
   entry. `VirtualReferenceConditions` only needs some norm and lattice
   witness. No specified away class, twisted class, obstruction or Hodge
   condition enters the reference. The recommended route is the Honda–Tate construction
   of JAMS §§10 and 18, pp. 408–410 and 437–439. For right multiplication
   by \(g\) on \(A\), each conjugate over \(K\) occurs with multiplicity
   \(n\). Ellipticity and the multiplier give absolute values \(\sqrt c\).
   The inverse of \(\Phi^r\) preserves the lattice, giving integrality at
   \(p\). The conjugate slopes at places of \(M\) above \(p\) are
   \(s_w=v_w(g)/v_w(p^r)\) and \(1-s_w\). The multiplicity criterion
   on pp. 437–438 requires \([M_w:\mathbf Q_p]s_w\in\mathbf Z\), since
   the maximal subfield splits the algebra and the multiplicity divided
   by the degree is one. This follows by the isocrystal decomposition on
   p. 438 and Lemmas 11.5–11.6. Away from \(p\) the same splitting removes
   the Brauer obstruction. There are no real places of \(M\).
2. For the adjustment of p. 409 over \(\mathbf Q[g]\), write
   \(g^s=\pi_0 t\) with \(\pi_0\) a Weil \(p^{rs}\)-number and \(t\)
   a unit at all places over \(p\). Apply Honda–Tate to \(\pi_0\), take a
   power to accommodate the field, and arrange the prime-local action of
   \(t\) on an appropriate lattice. This gives virtual Frobenius \(g^s\).
   Restrict scalars to period \(r\) and select the simple summand with
   eigenvalue \(g\) as on p. 409. Merely extending the base gives only
   the power. Use the simple algebra action and multiplicity criterion to
   obtain the desired module, then Lemma 9.2 with the tensor involution
   (p. 439) to obtain the compatible polarization. The commutant must be
   identified by virtual Tate comparison and regularity. An adelic frame
   requires integral comparisons at almost all primes.
3. For an alternative CM lift, a type on \(M\) must select
   \([M_w:\mathbf Q_p]s_w\) embeddings above each \(w\) in the convention
   where the selected embeddings contribute to the dimension. The counts
   at conjugate places are complementary. At a fixed place the slope is
   one half and one takes one embedding from each conjugate pair. This
   count concerns the auxiliary CM type. It does not impose the given
   integral PEL determinant on the reference. One still needs a polarized
   lift with action, reduction with those slopes, comparison of Frobenius
   with the required number, adjustment and descent to the original period.
   The Honda–Tate route avoids constructing this lift for rational existence.
4. `HarrisKottwitzRegularVirtualCorrectionStatement` applies to **any**
   such reference. `CanCorrectVirtual` asks first for the finite family
   of local changes and the trivial adjusted product. Lemma 15.2
   (pp. 423–429) supplies the reference invariant comparison needed here,
   including the CM argument of §13. The quotient of the prescribed and
   reference characters restricts to the product of the local difference
   characters, with neutral real difference (pp. 439–440). Both this
   comparison and the actual Tate and crystalline realization results are
   needed. Second, every unobstructed family must localize from a global
   class. Third, for every such lift of a matching family one must realize
   the class by a polarized virtual object with the specified frames, as
   in Lemmas 17.1 and 17.2 (pp. 434–435) and p. 440. The norm coordinates
   and remaining reciprocity steps are described in
   `HarrisKottwitzVirtualCorrection`. None of these existence or comparison
   theorems is proved here.

## Checked composition

`HarrisKottwitzRegularVirtualOccurrenceReductionStatement` has the two
inputs in the order above. The following Lean body typechecks for this
statement at the displayed parameters, with triple `t`. The auxiliary norm
witness has a dummy away component, which `HasMatchingNorm` ignores.

```lean
  intro ref correct hD ht
  obtain ⟨Z⟩ := ref hD ⟨ht.period, ht.matching.1, ht.regular, ht.multiplier,
    t.delta, ht.lattice, ht.matching.2.2⟩
  obtain ⟨Δ, ⟨β, hβ, hprod⟩, loc, realize⟩ := correct hD ht Z
  obtain ⟨b, hb⟩ := loc β hprod
  obtain ⟨Y, hY, hclasses⟩ := realize β b hβ hb
  exact ⟨Y, Δ, hclasses, Z, b, hY⟩
```

The output keeps the same realization functor for both comparisons at
\(p\), as well as a rational intertwiner linking the object to the reference.

Sources are R. Kottwitz, *Points on some Shimura varieties over finite
fields*, JAMS 5 (1992), §§10–11, 13–18, printed pp. 402–440, especially
pp. 409, 418–419, 423–429, 434–435 and 437–440,
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`,
and *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), pp. 658, 661–662,
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
