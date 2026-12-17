# Perverse sheaves supported on a closed subscheme

For a closed immersion $i:Z\hookrightarrow X$ over a finite field or
its algebraic closure, suppose $X$ is of finite type and $\ell$ differs
from the characteristic. The bounds in `ClosedImage` allow direct image
to restrict to `pushHeart` on the middle perverse hearts.

`ClosedHeartStatement` says that this functor is fully faithful and that
its essential image consists precisely of the objects with closed support
in $i(Z)$. A perverse sheaf $L$ on $Z$ is simple if and only if its
direct image is simple on $X$.

This is the heart version of the closed immersion support criterion.
Restriction to the open complement kills precisely the essential image.
Since restriction preserves monomorphisms, subobjects of objects in the
essential image belong to it as well. This is why the simplicity test
can be made in either heart.
