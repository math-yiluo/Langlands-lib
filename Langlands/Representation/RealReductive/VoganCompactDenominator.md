# Weight denominators and local nilpotence in compact directions

`WeightDenominator.ofWeight` constructs a denominator in a pair with finite-dimensional Lie algebra. It assumes a geometric embedding $s$ into a compatible pair, injective on both group and Lie algebra. The nonzero vector $Y$ satisfies $[H,Y]=cY$ with $c\ne 0$, and a continuous multiplicative character $\chi$ satisfies $\chi(k)\operatorname{Ad}(k)Y=Y$.

The nilpotence argument is internal linear algebra. On a finite-dimensional vector space, if $[A,B]=cB$ then $[A,B^n]=ncB^n$. Each nonzero power gives an eigenvector of the commutator operator with a different eigenvalue, so some power vanishes. Applying this to the adjoint representation gives nilpotence of $\operatorname{ad}Y$.

To check the tangent condition, map the curve and $Y$ into the compatible pair. Evaluate the transformed $Y$ on a functional taking value one at $s(Y)$. This gives the derivative of the inverse character. Testing against arbitrary functionals identifies the bracket with the corresponding scalar multiple of $s(Y)$. Inverting the character and reversing the bracket both negate that scalar, as required by `WeightDenominator`.

For any denominator mapped to a compatible pair, `nilOnTests_of_compact` assumes the image of $Y$ and a vector giving it nonzero weight both belong to the target compact Lie algebra. In every test module, the orbit span of a vector is finite-dimensional and stable under the compact Lie algebra by `ModuleRep.tangent_stable` and the tangent span condition. Restrict the two actions to this orbit span and apply the same commutator argument. This proves the local nilpotence condition used in `VoganPolarizationShift`.
