# Two subspaces in orbital interpolation

Arthur, *A stable trace formula III*, §5, Corollary 5.2, pp. 71–73, uses component decompositions respecting both local $M$-cuspidality and local instability. For the interpolation of `RowInterpolation`, these give two subspaces $C,N$ in one piece $X$ of a local test space $E$. This module derives an algebraic criterion for handling both subspaces at once.

For an operator $e$ with image in $X$, `Interpolation.Crosses D e X C N` requires $C,N\subset X$ and the following mapping properties. For every $L$ with $\varphi(Ly)=0$ for $(\varphi,y)\in D$, put $F=eL$. Then

$$F(X)\subset C+N,\quad F(C)\subset N,\quad F(N)\subset C,\quad F(C\cap N)=0.$$

These conditions allow $F$ to exchange two lines. The proof of `Crosses.split` therefore splits $e$ before applying the nilpotence criterion.

Choose a complement $H$ of $C\cap N$ in $E$. Extend $H\cap N$ to a complement of $C$, and project onto $C$ along this complement by $p$. This projection preserves $N$ because the $H$-part of each element of $N$ belongs to $H\cap N$. Set $q=1-p$. The successive images under $pF$ lie in $C$, $C\cap N$ and zero. Under $qF$ they lie in $X$, $N$ and zero, since $q$ kills $C$ and preserves $N$. Hence $pe$ and $qe$ both satisfy `Interpolation.Criterion`.

`localExpansion_of_crosses` applies this splitting to every piece of a family whose finite sums reconstruct the required local factors. Taking the product of each finite index set with the two choices of projection gives `localExpansion_of_criterion` and thus `LocalExpansion`. The mapping properties and reconstruction are hypotheses here.
