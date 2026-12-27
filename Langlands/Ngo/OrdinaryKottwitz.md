# The ordinary comparison for a given pair of finite fibres

`Langlands.Ngo.OrdinaryKottwitzStatement` is an internal reduction of the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, using the model volume factor in §8.2.5. It makes the ambient Kottwitz coordinate formula available for the passage to the full Picard quotient in §8.2.7.

Take an `OrdinaryPair` and a geometric Frobenius lift on the separable closure. Over the completed unramified field fix any two `CosetFibre` presentations for the induced coefficient operator preserving the valuation ring, with finite twisted groupoids. The respective centralizer models $M,N$ are assumed smooth with geometrically connected fibres.

There is a choice of ambient coordinates satisfying `HasKottwitzCoordinates`. This leaves both actions and both permutations unchanged. Fix any identification of the separable closures for the ambient orbit under which the set of completed parameters is the singleton $\{\xi\}$. For any two matching centralizer Haar measures $dt,du$, let

$$v=\operatorname{vol}_{dt}(M(\mathcal O_F)),\qquad w=\operatorname{vol}_{du}(N(\mathcal O_F)),$$

where the subgroups are the images of integral points. Both volumes are nonzero. The ordinary comparison is equivalent to

$$w\,\#_{\xi^{-1}} A=q^r v\,\#_{\rm st} B.$$

Here $q$ is the cardinality of the base field of the pair and $r$ is its intrinsic resultant exponent. The ambient count evaluates the inverse parameter in the chosen coordinates. The endoscopic count has constant weight one. Each count includes the automorphism denominators. The reduction leaves this equality to be proved.
