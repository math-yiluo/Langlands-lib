# Two evaluations of a Hecke class on a translated component

`Late.TranslatedLevel` combines the matching and expansion data at one finite level used for the translated sum in `ProjectedComparison`. It takes a global Hecke system, a map $q$ on classes, a linear parameter $\psi$ and the lower ranks. Its test $f$ and transferred tests agree on all active data. On this finite set the structure specifies `TranslatedLifts`, identifies their weights with the endoscopic coefficients, and gives `ProperValue` separately at every datum. Thus each transfer comes with lower class expansions, factorization of its lifts, and induction identities for the factors. The values of their products are read from a function $V$ on the full quotient. On the ambient side `LevelRows` gives individual coefficient expansions over the class of $\psi$ at its radius.

`TranslatedLevel.stable` applies `HeckeSystem.Specializes.level` and passes to the subtype of the active set. Within each summand it applies `LateLowerLiftsStatement` to the corresponding `ProperValue` witness. The new finite sum has the inverse orders, split signs and orbit weights of `TranslatedLifts.regroup`. With the split sign identity and the odd-pair hypothesis this gives the value of the transferred Hecke form at $f$ as

$$
\frac{d}{|H|}\sum_{y\in H}\epsilon(z+a+y)V(a+y),
$$

where $H$ is the connected subgroup, $d$ is the orbit count, $z$ is the Arthur element and $a$ is the selected block generator. `TranslatedLevel.compare` applies the trace expansion at the same nonnegative radius to `LevelRows.form`. It follows that the displayed expression equals the sum of the supplied rows, counted with their given complex values.

These implications use separation, injectivity on classes, ellipticity of the parameter, the hypotheses below the ambient degree and the indicated comparison inputs. They do not construct the Hecke system or its matching data. The calculation applies whenever the specified proper factorizations exist. `TranslatedLifts.proper` explains the strict degree drop in the application with an odd block at an even orthogonal group.
