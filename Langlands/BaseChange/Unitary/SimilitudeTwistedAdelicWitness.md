# Gram witnesses for an adelic norm class

`exists_adelicTwistedGram` constructs `TwistedGramWitness` from the local stable norm conditions on an adelic point. This is the adelic algebra step of the fibre calculation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61** (1990), pp. 285–286, (6.6)–(6.11).

The ordered norm commutes with projection at every place. The diagonal embedding also commutes with projection and with passage to principal adeles. Reversing the given stable conjugacy therefore places the ordered norm in the adelic stable class of the embedded rational point. In `upperGramPoints` coordinates this gives equality of the multipliers and local conjugacy of the underlying units. The generator acts in these coordinates by change of coefficients, so the ordered product is the one used by `TwistedGramWitness`.

The division hypothesis over the cyclic extension and the field centralizer allow `isConj_extended_of_local` to produce the adelic algebra conjugator. The construction `exists_twistedGramWitness` then supplies the centralizer unit and the Gram parameter using the involution norm on that field.

For a principal point, `exists_rationalTwistedGram` commutes the ordered norm with the principal map and uses the finite place $v₁$ of the global datum. `upperGramPoints_of_stablePrincipal` yields conjugacy of units over the ground field itself. The same Gram construction now applies over that field.
