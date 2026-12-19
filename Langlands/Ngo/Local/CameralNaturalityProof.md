# Naturality of cameral classes on the fixed Weil group

`Langlands.Ngo.Local.cameralNaturality` proves `CameralNaturalityStatement`.
The proof implements the change of point and arithmetic compatibility
of the coinvariant description in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§3.7.3, 3.9 and 8.2.4.

1. `coinvariants_change` descends a linear equivalence intertwining the
   two group actions along an isomorphism of groups. Descend its inverse
   too and verify both compositions on representatives.
2. `cameral_frobenius` applies this construction to the identity on
   cocharacters with the given identification of inertia. Apply
   `cameralTransport` to the semilinear maps and the same pair twice.
   The induced cocharacter map sends the class of $m$ to the class of
   $\tau(\phi)m$. Every class has a representative, so the map agrees
   under the identification with `inertiaCoinvariantAction`. The three
   squares for generic points, torsion and centre follow by substitution.
3. `cameral_translate_eval` moves the Weyl action from the translated
   branch to the character argument of a generic point. The fixed Weil
   condition moves it onto the cover factor of the tensor product. The
   interchange of tensor factors commutes with that action, as checked
   on pure tensors and sums.
4. `cameral_formula` applies `tameWeilQuotient` to the character and
   cocharacter representations. Their pairing is invariant because the
   cocharacter action uses the inverse Weyl element. Freeness of the
   branch orbit implies that equal actions on the splitting field have
   equal Weyl images. Thus `cameralCentre_of_formula` supplies the full
   comparison on the restriction of the integral branch to the cover.
5. Apply this construction first to the original point and then to the
   translate, precomposing the branch on the normalization with the
   normalized action. The identity $w\pi'(i)=\pi(i)w$ transports the
   generic equivariance and residue invariance. For the comparison of
   class maps apply `cameralTransport` over the identity field maps.
   `coinvariants_change` upgrades the cocharacter map to an equivalence.
   The character action descends to the identity on $X/Q$ by factoring
   the projection through the coinvariants for the entire Weyl group.
   This removes the pullback from the central comparison.

## Application to the cameral algebra of an arc

`cameralNaturalityAtPoint` specializes the result to the branch of a
chosen free cameral lift. `cameralSplitting` supplies the tame field
data, the free orbit on the generic fibre and its compatibility with
the normalization. Base change supplies the dimension from the rank of
the cameral algebra. For $x'=x\circ w$, `monodromy_comp` conjugates
monodromy by $w^{-1}$. Conjugation leaves its kernel unchanged, so the
two monodromy fields coincide inside the chosen geometric closure.
Equivariance of the normalization map and the formula on cameral
functions identify the translated branch with $x'$ on those functions.
