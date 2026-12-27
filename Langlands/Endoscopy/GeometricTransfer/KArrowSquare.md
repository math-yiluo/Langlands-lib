# Naturality of the real pairing

For the pairings in Mœglin–Waldspurger I.2.3 and I.4.13, the two projections used to compare transfer factors require functoriality of the pairing. `Arrow.Square` is a map from one two-term complex of real tori to another in character coordinates. If their character differentials are $p:N\to M$ and $p':N'\to M'$, a square consists of equivariant maps $a:M'\to M$ and $b:N'\to N$ with $pb=ap'$.

`Square.geometric` takes a geometric cycle forward by precomposition with $a,b$. `Square.dual` takes a Weil cycle in the other direction via the corresponding maps of complex dual tori. In particular the continuity condition after evaluation on an integral form is preserved by precomposing the form.

`Square.natural` proves `TorusComplex.Natural` for the pairing of `KArrowPairing` on finite free character groups. The proof composes both real phase logarithms and both integral forms with the respective character maps. Equivariance and commutativity give the defining identities for the resulting logarithms. The two evaluations at integral forms agree by construction, and `contract_comp` identifies the remaining contractions over complex units. Applying the logarithmic evaluation formula on both sides gives the result for all cycles.
