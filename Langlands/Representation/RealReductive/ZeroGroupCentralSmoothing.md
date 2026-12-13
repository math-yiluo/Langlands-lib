# Central equations after projecting differentiation directions

These internal lemmas prepare the finite-dimensional part of the argument of
Harish-Chandra, *Harmonic analysis on real reductive groups I* (1975), §18,
Theorem 1, printed pp. 147–148, for smoothing on ${}^0G$.

`zeroDirection` projects onto ${}^0\mathfrak g$ along the split center. Its
complexification changes every element by a central vector, so the induced
enveloping algebra endomorphism $Q$ (`zeroDirectionMap`) preserves the center
$Z$. For a smooth center-finite function $f$ realized in a differential module,
the central orbit for the action precomposed with $Q$ is contained in the
original central span. Its annihilator $I\subset Z$ thus has finite codimension.
The inclusion of the given module into the smooth functions intertwines the
enveloping actions, giving $D(Qz)f=0$ for $z\in I$.

`exists_smoothIntegral_of_right_translates` constructs a smooth function by
integrating $a(s)f(gj(s))$ over a compact parameter space with finite Borel
measure and continuous $a,j$. The smooth scalar integral theorem passes
$D(z)$ through this integral. For $z\in Z$ it commutes with right translation
by the inner-type hypothesis, preserving each homogeneous central equation.
