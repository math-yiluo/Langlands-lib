# Constancy of proper pullback in a connected family

`Langlands.Ngo.Counting.connectedFamily` proves `ConnectedFamilyStatement`.
Let \(X,T\) be separated of finite type over an algebraically closed field
\(K\) of positive characteristic different from the prime \(\ell\), with
\(T\) connected. The proof compares the actions of two fibres of a
\(T\)-automorphism \(h\) of \(P=T\times X\) on the whole complex
\[
  M=Ra_{X!}\mathbf 1_X,
\]
where \(a_Y\) denotes the structure map of \(Y\) and the coefficients are
\(\overline{\mathbf Q}_\ell\). This is `compactUnit ℓ X`.

## Two descriptions of the product

Write \(p,r\) for the first and second projections, and let \(q=r\circ h\).
The pair \((p,q)\) also presents \(P\) as a product because \(h\) is an
isomorphism and \(p\circ h=p\). For \(u=q,r\), base change for lower
shriek followed by the identification \(u^*\mathbf 1_X\simeq\mathbf 1_P\)
gives an isomorphism
\[
  E_u:a_T^*M\xrightarrow{\sim}Rp_!\mathbf 1_P .
\]
The proof uses the endomorphism \(A=E_r^{-1}\circ E_q\) of \(a_T^*M\).

For a rational point \(s\), let \(j_s\) be `familyInclusion X s`.
The square with sides \(j_s,a_X,p,s\) is cartesian by cancellation
against the product square for \(r\), since \(r\circ j_s=\mathrm{id}_X\).
Let \(B_s:s^*Rp_!\mathbf 1_P\to M\) be its base-change map and
\(\eta_s:M\to s^*a_T^*M\) the canonical identification `sectionIso`.
For \(u\circ j_s\) proper, `exchange_section` gives
\[
  B_s\circ s^*E_u\circ\eta_s=(u\circ j_s)^*
\]
with the right side interpreted as `compactUnitMap`.

Two compatibility checks establish this formula. `exchange_paste`
applies horizontal pasting for lower shriek base change. Naturality
moves the unit identification for \(u\) across the fibre square, and
the composition law for pullback on the unit combines the two
coefficient identifications. The outer square lies over the identity
of the point. Here `exchange_point` uses the description of base
change as a mate under the adjunctions for proper maps. The unit
identity for mates and the identification of the pushforward along
the identity reduce this map to the adjunction unit and composition
isomorphism defining `compactPullback`, followed by the coefficient
identification.

For \(u=r\) the right side is the identity by `compactUnitMap_id`.
For \(u=q\) the relation \(h\circ j_s=j_s\circ f\) gives
\(q\circ j_s=f\). Cancelling the first comparison in the second gives
\(\eta_s^{-1}\circ s^*A\circ\eta_s=f^*\). The same calculation at
\(t\) gives \(g^*\).

## Evaluating endomorphisms of constant complexes

`constant_eval` shows that any endomorphism of \(a_T^*M\) gives the
same endomorphism of \(M\) at \(s\) and \(t\). First, `unit_dichotomy`
shows that every endomorphism of \(\mathbf 1_T\) is zero or invertible.
The inclusion of bounded constructible complexes is faithful and
reflects isomorphisms. In the derived category, fullness of the
degree-zero embedding reduces the assertion to endomorphisms of the
regular module. The regular module and section ring descriptions
express these as continuous coefficient functions on \(T\) valued in
a finite intermediate field. Connectedness and total disconnectedness
of the coefficient space make each function constant. A nonzero
constant has a constant inverse in the same field.

Over the separably closed point, decompose \(M\) as a finite direct
sum of shifts of the unit. Naturality of `sectionIso` lets
`evaluate_entry` evaluate the matrix entries separately. For unequal
shifts the Hom set **at the point** is a subsingleton, so the two
evaluations agree. For equal shifts the zero-or-invertible property
holds on \(T\) by the monoidal unit isomorphism and compatibility of
pullback with shifts. From an entry \(b\) subtract the pullback of its
evaluation at \(s\). The difference evaluates to zero at \(s\), so it
cannot be invertible unless the summand at the point is zero. In the
zero case equality is automatic. Otherwise the difference vanishes
and evaluation at \(t\) recovers the same entry. The biproduct
identities now give equality on \(M\).

Applying this result to \(A\) gives equality of the two `compactUnitMap`
morphisms. Applying the graded Hom functor in degree \(-i\) yields
equality of `compactMap` in every cohomological degree \(i\).
