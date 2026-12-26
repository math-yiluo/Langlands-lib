# Uniqueness of the selected integral entry

The compact restriction argument permits a disconnected ambient group. The later counted applications require one connected reductive group scheme by `C.level.reductive`. In the exceptional application both the conjugator and the original lift are required in that same group. In the full even orthogonal case only their residual product lies in \(SO\), so a further transfer between the two groups is needed.

This supplies the continuation step from the common convergence region to the normalized comparison in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It applies to the single ordered pair consisting of the source parabolic and the pullback of the Weyl target.

## Compact restrictions

`LeviParabolic.MeromorphicEntry.UniformTests` specifies one domain of compact restriction tests for all flat inputs. Its complement avoids a punctured neighborhood of every point. On that domain each scalar test has an analytic quotient presentation.

`LeviParabolic.MeromorphicEntry.quotients` takes the denominator in the definition of one meromorphic entry. Its numerator on a flat input is a finite sum with entire coefficients and flat output sections. Restriction to the compact subgroup makes those sections constant in the parameter. Testing with any linear functional therefore gives a quotient of entire functions. The same denominator works for every input and every test, and its zeros are isolated.

For two entries agreeing on a set accumulating at \(s\), discard the two zero sets near \(s\). `eq_of_overlap` compares the scalar quotients by the identity theorem. At each parameter where both denominators are nonzero, every input admits a flat extension by hypothesis, and restriction on the output is injective by Iwasawa decomposition. Hence the operators agree on a punctured neighborhood of every point. The proof makes no assertion about assigned values at poles.

`Conjugator.iwasawa_source` transfers the target decomposition back along a representative in the compact subgroup. `Lift.germ_of_overlap` uses it for the pullback parabolic. `IntegralFamily.germ_of_level` applies this uniqueness result when one entry comes from the Weyl family and the other realizes the same-Levi integral on an accumulating subset of the initial domain. Right invariance and the mass
\[
 \nu(\text{compact patch})=\mu(\mathcal O)^{\dim(\text{inversion space})}
\]
are hypotheses on the quotient measure. They supply the precise mass used by the equivalence between integration in the compact model and realization on the Weyl quotient. Pulling the realized integral back identifies the entries on the overlap.

## Applications

`PositiveStep.framed_value_of_integral` compares the given entry with `leviEntry` and applies the ordinary germ specialization. `framed_exceptional_of_integral` uses the measure and selected entry of the original self-lift. It aligns the residual inducing action, transports the meromorphic expansion by the compact conjugator, and identifies the translated operator on its regular domain. The translated family has the same initial domain as the positive step. The resulting germ at zero supplies the exceptional specialization with left translation on the source.

Both applications assume meromorphy only of the supplied entry in this integral comparison. They retain existence of a normalized value on the frame, the Jacquet line, compatibility of the frame and graded data, transport and the positive chain of coefficient identities. In particular these lemmas do not construct normalized values from unnormalized meromorphy.
