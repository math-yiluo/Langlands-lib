# Effective descent of torsors over parameter tests

For a family of parameters $a$ over $A$ and a commutative group scheme $J$
on the coefficient scheme, `parameterStack X J a` is the pseudofunctor
of unframed torsors on the varying curves. On $T\to A$ it uses torsors
under the pullback of $J$ along the parameter $a_T$. The morphism universe
is lifted as in the classifying stack of scheme torsors. For the regular
centralizer these are the Picard groupoids in Ngô, *Le lemme fondamental
pour les algèbres de Lie* (2010), §4.3 and §4.5.6, pp. 58–62.

If $J$ is affine over the coefficient scheme, `parameterStack_isStack`
proves effective descent in the fppf topology on schemes over $A$. Indeed,
after forgetting the map to the coefficient scheme, `parameterTests` is
composition with the structure map of $A$, pullback along the curve and
then the forgetful functor. These operations preserve pullbacks and take
covering sieves to covering sieves. The slice forgetful functor reflects
pullbacks, and the slice topology tests sieves after forgetting. Thus the
stack transport theorem applies to the classifying stack of $J$. This
argument gives descent of torsors and their arrows, without any claim
that their presheaf of isomorphism classes is a sheaf.
