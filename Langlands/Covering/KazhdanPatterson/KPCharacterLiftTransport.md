# Transport of character lifts

The character relation `IsKPCharacterLift` uses particular models of two representations. The lemmas `of_equiv_right` and `of_equiv_left` show that replacing either model by an equivalent one preserves the relation. These are formal consequences of the definition used for Zou's metaplectic correspondence.

An intertwining equivalence transports irreducibility and admissibility. On the cover its surjectivity also transports the prescribed action of the coefficient group. The proof keeps the witnesses for the character values in the defining identity and applies `JacquetLanglands.hasCharacterValue_iff_of_equivariant` at each relevant point. Thus the same numerical identity works in the new model.
