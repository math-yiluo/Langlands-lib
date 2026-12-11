# The continued constant term of split torus Eisenstein series on a finite central covering

`coverTorusContinuedConstantTerm` proves `CoverTorusContinuedConstantTermStatement` in
universes `u` and `v`. It constructs the projection onto the split Levi torus and Weyl
conjugations together with their inducing characters. For these choices the formula holds
at every point of the covering and every parameter in the intersection of the supplied
holomorphy domains.

## Mathematical origin

Mœglin and Waldspurger, *Spectral decomposition and Eisenstein series* (Cambridge Tracts
in Mathematics 113, 1995), II.1.7 (i), printed pp. 92–93, unfold the constant term over the
rational Bruhat cells. IV.1.8 (b) and IV.1.9 (c)(iii), printed p. 140, give continuation of
the intertwining operators and the continued constant-term formula. Their covering
conventions and rational and unipotent lifts are in I.1.1 and I.1.3, printed pp. 2–4.
The Lean proof uses `coverEisensteinMeromorphicContinuation`, the finite-covering version
of the Fréchet continuation of Bernstein and Lapid, *On the meromorphic continuation of
Eisenstein series* (J. Amer. Math. Soc. 37, 2024), Theorem 2.3 (1), p. 191, and the
corollary of §8.6, p. 226.

## Lean proof

1. The split component of a split Levi torus is the entire Levi. The parabolic root
   presentation identifies the Levi image with the centralizer of the ambient maximal
   split torus. Rational Bruhat factorization then gives representatives indexed by the
   finite relative Weyl group. The embedding of rational points into adelic points
   identifies the corresponding double cosets. Conjugation of the Levi image gives
   the Levi automorphisms, and `leviRetraction` gives the projection onto the Levi.
2. Conjugation by the rational lift of a representative transports the inducing subgroup
   and character via `MulEquiv.subgroupMap`. The inverse conjugation preserves the covered
   Levi, the covering kernel and the lift of the rational Levi. This transports the
   centralizer condition, continuity, triviality on the rational lift and injectivity
   on the kernel.
3. In the regular chamber, `coverConstantTermOrbitBound` supplies the integrable bound
   for `coverConstantTermBruhat`. For each Weyl representative, the geometric-lemma datum
   with identity parabolic inclusions makes the outer rational quotient a singleton.
   The identity datum also identifies the rational lattices of the stabilizer and
   intertwining integrals. After removing the rational translate by
   `coverStabilizerInvariance`, both integrals use the quotient of the same normalized
   Haar measure. The factor `heightPower (weylParameter ...)` cancels the inverse height
   in `intertwiningOperator`.
4. The compact-finite section is an automorphic function on the inducing quotient.
   The Fréchet continuation theorem supplies germs of its Eisenstein series, and
   `exists_frechetGerms_on_commonDomain` gives them a common scalar holomorphy domain.
   Scalar uniqueness from the regular chamber identifies its evaluations with those of
   any supplied continuation on their overlap. Point evaluations separate the Fréchet
   space, so `IsMeromorphicOn.exists_isMeromorphicOn_of_observations` gives germs on the
   supplied continuation's domain. Compactness of the rational unipotent quotient makes
   `UniformGrowthFrechetSpace.constantTermEvaluation` continuous linear. Thus the
   constant term evaluated at each point is meromorphic with the supplied domain.
5. In linear coordinates every Weyl height factor is entire. The finite sum is
   meromorphic on the intersection of the intertwining holomorphy domains. There is a
   common regular chamber for the Bruhat formula and the identities defining all the
   continuations. Applying `ParabolicRootPresentation.eqOn_of_regularParameter` to the
   two scalar functions gives the formula at every parameter in the common domain.
