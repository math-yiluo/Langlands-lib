# The translated split Cartan for multiplier minus one in rank two

`HarrisNormOneNegativeCartanCoverStatement` assumes one real place and rank
two. It gives a fixed norm-one point with Witt diagonal \((1,-1)\). Every
regular point of multiplier \(-1\) is conjugate to the product of this
point and a split exponential with parameter \(t\ge 0\) and bounded angles.

The coordinate exchange from `harrisRankTwoExchange` acts by the Witt
signs. Order an eigenframe with the larger eigenvalue modulus first. The
signature pairing in `exists_hyperbolic_partner` identifies the second
eigenvalue as the negative inverse conjugate of the first. Writing the
first as \(e^t e^{i\theta}\) gives the second as \(-e^{-t} e^{i\theta}\).
The split eigenvalue formula realizes this spectrum in the translated
Cartan. The signature-unitary conjugacy theorem upgrades the complex
matrix intertwiner to a unitary one, which lifts to ordinary conjugacy
at the real point.
