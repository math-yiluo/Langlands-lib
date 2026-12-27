# The character on the full local Picard group

`Langlands.Ngo.FullPicardWeightStatement` states a consequence of the finite kernel comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.7, pp. 147–149. It expresses descent on loop representatives so the resulting character can be evaluated on the entire full quotient.

Use a smooth full integral model and its relative identity component with connected fibres. Take a coefficient automorphism of the completed unramified field induced from the unramified Galois group, preserving and reflecting integrality. Assume the centralizer is affine and locally of finite type, the full integral conjugation law holds, and a neutral `CosetFibre` has finite twists. Its coordinates identify neutral twist coinvariants with the Galois coinvariants of cocharacters.

`loopCharacter` projects a loop to the neutral quotient and its twist coinvariants, then evaluates the inverse parameter in these coordinates. `TrivialOnModel` tests triviality on all integral points of the full model over the completed valuation ring. `DescendsTo` asks that a character of the **full twist coinvariants** agree on every loop. Such a character exists uniquely exactly when the integral test holds.

The conclusion `HasFullWeight` gives a `FullFibre` on the same Lie cosets with the same permutation, the full action on representatives and a finite twisted groupoid. Its stable mass equals the neutral stable mass. For each descending character its weighted mass equals the neutral weighted mass. Failure of the integral test forces the neutral weighted mass to vanish. All masses retain automorphism denominators.

The connection with `FullPicardMassStatement` is that a full integral loop projects into the finite kernel of the neutral to full projection, so its neutral twist class is torsion. Hence descent on torsion already detects the integral test. The statement imposes no Kottwitz normalization on the supplied coordinates and does not assert the test for a particular endoscopic parameter.
