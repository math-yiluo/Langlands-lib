# Coinduction from a normal subgroup of finite index with an isotypic result

Let \(K\) be a normal subgroup of finite index \(c=[L:K]\) of a group \(L\), and let \(U\) be a
complex representation of \(K\) on a space \(W\). For \(x\in L\) the conjugate \(U^x\) is
\(\kappa\mapsto U(x\kappa x^{-1})\). Let \(Q=\mathrm{Coind}_K^L U\) be the coinduction: Mathlib's
`Representation.coind K.subtype U` on the space `coindV K.subtype U` of functions
\(f\colon L\to W\) with \(f(\kappa y)=U(\kappa)f(y)\), where \(L\) acts by right translation.

The main theorem `exists_piRepresentation_equiv_of_coind` makes the following assumptions:

- \(U\) is semisimple and finitely generated over the group algebra \(\mathbb C[K]\);
- \(U^x\cong U\) for every \(x\in L\);
- \(\tau\) is an irreducible complex representation of \(L\);
- every minimal nonzero subrepresentation \(Y\) of \(Q\) that receives a nonzero \(K\)-intertwiner
  from \(U\) has a nonzero \(L\)-intertwiner to \(\tau\).

Under these assumptions there is \(k\in\mathbb N\) with

\[
(\tau|_K)^{k}\;\cong\;U^{\,c}
\]

as representations of \(K\). Here a power \(\rho^{n}\) is the product of \(n\) copies, written
`piRepresentation fun _ : Fin n => ρ`. The proof combines three standard facts of Clifford theory.

1. Mackey's formula for a normal subgroup: \(Q|_K\) is the product over the cosets of the
   conjugates of \(U\), hence \(U^c\).
2. Semisimplicity ascends along subgroups of finite index (Maschke's averaging over the cosets).
3. Frobenius reciprocity: a nonzero \(L\)-map out of \(Q\) is nonzero on a function supported
   on \(K\).

Together they show that \(Q\) is a finite direct sum of copies of \(\tau\). The theorem needs no
finite dimensionality, admissibility or smoothness.

## Products of representations

For a family \(\rho_i\) of complex representations of a group \(G\) on spaces \(V_i\):

- `piRepresentation ρ` is the representation of \(G\) on \(\prod_i V_i\) acting componentwise
  (`piRepresentation_apply`).
- `piRepresentationCongr e` is the product of a family of equivalences \(\rho_i\cong\sigma_i\).
  `piRepresentationReindex f ρ` reindexes the copies of a single representation along a bijection
  \(f\colon\iota\simeq\iota'\) of index types.
- `piProj ρ i` is the projection onto the factor \(i\), an intertwiner.
- `piAsModuleEquiv ρ`: as a module over \(\mathbb C[G]\), the product representation is the
  product of the modules of the factors. The map is the product of the module maps of the
  projections.
- `isSemisimpleRepresentation_piRepresentation`, `finite_asModule_piRepresentation`: a finite
  product of semisimple (respectively finitely generated) representations is semisimple
  (respectively finitely generated). Both statements are transported from modules along
  `piAsModuleEquiv`.

## General helpers

Let \(\rho\) be a complex representation of \(G\) on \(V\).

- `equivOfAsModule e` turns an isomorphism of \(\mathbb C[G]\)-modules
  \(\rho\text{-module}\cong\sigma\text{-module}\) into an equivalence of representations, with the
  same underlying map.
- `piRepresentationComp ρ φ`: restricting a product representation along a homomorphism
  \(\varphi\) gives the product of the restrictions. The underlying map is the identity.
- `finite_asModule_of_comp_subtype K ρ`: if \(\rho|_K\) is finitely generated over
  \(\mathbb C[K]\) for a subgroup \(K\), then \(\rho\) is finitely generated over \(\mathbb C[G]\)
  by the same finite set. The \(\mathbb C[G]\)-span \(N\) of the generators is stable under \(K\),
  so it gives a \(K\)-subrepresentation containing the \(\mathbb C[K]\)-span of the generators,
  which is everything.
- `projOfIsCompl h`: for complementary subrepresentations \(Y,Y'\) of \(\rho\), the projection
  onto \(Y\) along \(Y'\) is an intertwiner \(\rho\to Y\). It is the linear projection of Mathlib
  (`Submodule.projectionOnto`); it commutes with \(\rho(g)\) because both \(Y\) and \(Y'\) are
  stable. `projOfIsCompl_apply_of_mem`: it is the identity on \(Y\).

The module also uses the following Library declarations:

- `Langlands.Clifford.equivComp` (restriction of an equivalence along a homomorphism);
- `Langlands.NormalRestrictionOrbit.subrepresentationAsModuleEquiv` (a subrepresentation as a
  module is the corresponding submodule of the ambient module);
- `Langlands.Induction.asModuleLinearEquiv` (an equivalence of representations as an
  isomorphism of modules).

## Mackey's formula for a normal subgroup

Let \(K\) be normal in \(L\). Write \(\bar q\in L\) for the chosen representative of a right coset
\(q\in K\backslash L\) (Library `Cosets K`, with representative `q.out`).

- `conjugateRepresentation K U x` is \(U^x\colon\kappa\mapsto U(x\kappa x^{-1})\)
  (`conjugateRepresentation_apply`).
- `coindRestrictionEquiv K U` is the equivalence
  \(Q|_K\cong\prod_{q\in K\backslash L}U^{\bar q}\), \(f\mapsto (f(\bar q))_q\). Its inverse sends
  \((v_q)_q\) to \(y\mapsto U(\kappa_y)\,v_{Ky}\), where \(y=\kappa_y\,\overline{Ky}\) is the
  Library factorization `factor`/`coset` of `Langlands.FiniteRepresentation.Induction`. The
  \(K\)-equivariance is the computation
  \(f(\bar q\kappa)=f\big((\bar q\kappa\bar q^{-1})\bar q\big)=U(\bar q\kappa\bar q^{-1})f(\bar q)\),
  which uses normality of \(K\).
- `cosetsEquivFin K` enumerates the right cosets of a subgroup of finite index by
  `Fin K.index`.
- `coindRestrictionEquivPi K U hconj`: given equivalences \(U^x\cong U\) for all \(x\in L\), this
  is the equivalence \(Q|_K\cong U^{[L:K]}\), the composite of the three equivalences above.

## Frobenius nonvanishing

- `exists_apply_extendByZero_ne_zero`: for a subgroup \(K\) of finite index and a nonzero
  \(L\)-intertwiner \(F\) from \(Q\) to any representation, there is \(v\in W\) with
  \(F(e_v)\ne0\). Here \(e_v\) is `extendByZero K U v`, the function supported on \(K\) with value
  \(U(\kappa)v\) at \(\kappa\in K\). The proof writes every \(f\in Q\) as
  \(\sum_q Q(\bar q^{-1})\,e_{f(\bar q)}\) (Library `sum_coind_extendByZero`). If \(F\) vanished
  on every \(e_v\), it would vanish on \(Q\) because it commutes with \(Q(\bar q^{-1})\).

## The main theorem

`coindVAddCommGroup` is a local instance. It records that `coindV K.subtype U` is an additive
group (Mathlib's `Submodule.addCommGroup`), because instance search does not find this structure
by itself: the semiring structure of \(\mathbb C\) recorded in `coindV` is not syntactically the
one underlying `Submodule.addCommGroup`.

`exists_piRepresentation_equiv_of_coind K U τ hU hfin hconj hτ hY` has the following hypotheses:

- `hU : IsSemisimpleRepresentation U`;
- `hfin : Module.Finite ℂ[K] U.asModule`;
- `hconj`: \(U^x\cong U\) for all \(x\in L\);
- `hτ : τ.IsIrreducible`;
- `hY`: for every subrepresentation \(Y\) of \(Q\) that is an atom of the lattice of
  subrepresentations and has a nonzero \(K\)-intertwiner \(U\to Y|_K\), there is a nonzero
  \(L\)-intertwiner \(Y\to\tau\).

The conclusion is that some \(k\) has `piRepresentation (fun _ : Fin k => τ.comp K.subtype)`
equivalent to `piRepresentation (fun _ : Fin K.index => U)`.

Proof, as implemented:

1. `coindRestrictionEquivPi` gives \(e_1\colon Q|_K\cong U^{c}\). Hence \(Q|_K\) is semisimple
   (`isSemisimpleRepresentation_piRepresentation` and
   `Langlands.Weil.InductionSemisimplicity.semisimple_equiv`). Then \(Q\) is semisimple by the
   Library ascent theorem `finiteIndexSemisimplicityAscent` (a semisimple restriction to a
   subgroup of finite index forces semisimplicity, BZ76 Lemma 2.9(a)).
2. \(Q|_K\) is finitely generated over \(\mathbb C[K]\), being isomorphic to \(U^c\)
   (`finite_asModule_piRepresentation`). Hence \(Q\) is finitely generated over \(\mathbb C[L]\)
   (`finite_asModule_of_comp_subtype`).
3. The \(\mathbb C[L]\)-module of \(Q\) is isotypic of type \(\tau\) (Mathlib's
   `IsIsotypicOfType`). Let \(m\) be a simple submodule and \(Y\) the corresponding
   subrepresentation, an atom. By semisimplicity, \(Y\) has a complement \(Y'\), and the projection
   \(p\colon Q\to Y\) along \(Y'\) is nonzero. By the Frobenius nonvanishing lemma,
   \(p(e_v)\ne0\) for some \(v\). So \(p\circ e\colon U\to Y|_K\), with \(e\) the
   \(K\)-intertwiner `extendByZeroIntertwining`, is a nonzero \(K\)-intertwiner, and `hY` gives a
   nonzero \(F\colon Y\to\tau\). Transported to \(m\), \(F\) is a nonzero module map between
   simple modules, hence bijective by Schur's lemma (Mathlib's `LinearMap.bijective_or_eq_zero`).
4. The \(\mathbb C[L]\)-module of \(Q\) is semisimple (step 1), finitely generated (step 2) and
   isotypic of type \(\tau\) (step 3). A module with these three properties is isomorphic to
   \(\tau^k\) for some \(k\) (Mathlib's `IsIsotypicOfType.linearEquiv_fun`, which assumes the
   semisimplicity instance; isotypy and finite generation alone do not suffice, as a unipotent
   two-dimensional representation of \(\mathbb Z\) shows). Converted by `piAsModuleEquiv` and
   `equivOfAsModule`, this gives an equivalence \(e_2\colon Q\cong\tau^k\). Restricting \(e_2\) to
   \(K\) and composing with \(e_1\) gives \((\tau|_K)^k\cong Q|_K\cong U^c\).

The theorem asserts only the existence of \(k\); this file does not determine its value.
