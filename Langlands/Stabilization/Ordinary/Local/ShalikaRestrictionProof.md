# Agreement of Shalika representatives on a neighborhood subspace

In `shalikaRestriction`, let $W$ and $L_D$ be the geometric duals for the
regular filters at $C$ and $D$, respectively. Since $D\subseteq C$, every
test vanishing near $C$ vanishes near $D$. Taking annihilators gives
$L_D\le W$. Finite dimensionality passes from the local test quotient at
$C$ to $W$, then to $L_D$ and back to the quotient at $D$.

The sum of the local duals at individual points grows with the parameter
set, so `nearClasses A p D` is finer than `nearClasses A p C`. Thus for
each test class $f$ the difference $g\delta-h\delta$ vanishes on $f$
eventually near $D$. The difference lies in $W$. Applying
`Germs.uniformGermAnnihilation` to the whole test quotient gives eventual
equality of the two distributions, simultaneously on all tests. Also,
every neighborhood subspace at $D$ contains `supportedOn A p D`. For
$\delta$ in this subspace the defining identity of $g$ gives
$g\delta(f)=\delta(f)$ for each $f$, hence $g\delta=\delta$.

Restrict the distribution filter to stable inputs. For each test in the
stable kernel, $g\delta$ eventually vanishes on that test because $\delta$
does. Applying uniform annihilation again to this kernel shows that
$g\delta$ is eventually stable. Combine this with equality to $h\delta$,
which belongs to $L_D$, and extract one neighborhood on whose entire
support subspace the conclusions hold.

Shrink this neighborhood using `StableCutoffs` so that every index
occurring in a stable row stays inside whenever the row index is inside.
Each evaluation is supported at its own parameter because a test vanishing
near that parameter vanishes at the index. The stable row is a finite
linear combination of these evaluations, so it too belongs to the support
subspace. It annihilates the stable kernel by definition. The two
representatives therefore agree on both kinds of rows, with the common
stable row value in $L_D\cap\mathrm{stableDual}(A,s)$.
