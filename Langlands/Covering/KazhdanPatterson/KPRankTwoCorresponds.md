# The rank-two relation and conditional injectivity

`KPRankTwoCorresponds` names the relation used locally in
`KPRankTwoLocalCorrespondenceStatement`. It combines `IsKPCharacterLift`
for twist zero with existence of scalar characters satisfying
ω̃(s(zⁿ)) = ω(z). This is a factoring of the relation in the Library
statement for Flicker's local theorem, §5.2.

`rankTwo_injective_of_star` deduces the second assertion of that statement
from `KPStarCharacterDeterminationStatement`. Given equivalent ordinary
representations, evaluation on a nonzero vector shows their scalar
characters agree. Restricting the first central character along the scalar
power map shows the shared character is trivial on μₙ. Both central
characters on the cover restrict to ε on μₙ by genuineness and
irreducibility (`rankTwo_genuine_centralCharacter`). They agree by the
unique extension theorem in `KPRankTwoCentralCharacters`.

For x with xⁿ regular semisimple, at each n-th root of xⁿ the ordinary
character values in the two lift identities coincide by transport through
the equivalence and uniqueness. The sums agree term by term. The ordinary
Weyl differential is invertible at xⁿ on the quotient by its centralizer,
so the discriminant factor there is nonzero. Cancellation gives equal
character values at the star element. The assumed determination theorem
then supplies an isomorphism of genuine smooth representations.
