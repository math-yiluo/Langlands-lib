# Computing the descent weight of a central section

`centralUnitWeight` proves `CentralUnitWeightStatement`. This is the
central case of the indicator and component factors in J. Arthur,
*A stable trace formula I. General expansions*, §2, (2.4), pp. 27–28.

Let $x=i(z)$ for a central homomorphism $i:Z\to G$. On every test scheme
$T$, the pullback of $x$ commutes with every point of $G(T)$. The point
centralizer is therefore the whole subgroup functor and is represented by
the identity of $G$. Its full model is connected reductive by transport
from $G$. Thus `ConnectedCentralizer.neutral_represents` shows that the
neutral inclusion represents the same functor. Comparing it with the
identity gives an isomorphism whose underlying map is that inclusion.
Transporting central cocharacters through the isomorphism proves
ellipticity.

`ConnectedCentralizer.component_card` gives order one for both rational
and stable components. The rational component group is consequently a
subsingleton, and each of its subgroups contains the identity, so each
has order one as well.

Finally `localSection_central` makes each conjugate of $x_v$ equal to
$x_v$. The outside-level condition for any adelic conjugator is exactly
$z\in Z_{S,o}$. When it holds the identity is a witness. Substituting
this equivalence and ellipticity into `invariantWeight` gives the stated
indicator. The central translation stabilizer in (2.6) is a separate
group.
