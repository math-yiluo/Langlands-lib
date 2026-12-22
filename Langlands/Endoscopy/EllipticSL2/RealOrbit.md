# The two real elliptic group orbital integrals

Consider the real specialization of the matrix model in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.2.1), and the orbital difference in (2.5.1). Write $d<0$, $z=a+b\eta$ of norm one with $b\ne0$. For a smooth compactly supported $f$ in four real coordinates, `restrict` evaluates $f((a,w),(x,v))$ at the matrix
$$\begin{pmatrix}a+x&v+w\\v-w&a-x\end{pmatrix}.$$
This restriction has compact support since the coordinates recover the entire matrix and the special linear group is closed.

Write $O_\mu(\delta)$ for the integral of this restriction at $g^{-1}\delta g$ with group Haar measure $\mu$. The identity `groupOrbit_difference` is
$$ b\bigl(O_\mu(M_d(z))-O_\mu(M_d(z^{-1}))\bigr)
   = C_\mu(d)\,\mathrm{integral}(d,f,(a,b)),$$
where $C_\mu(d)$ is `RealPlane.scale` and `integral` is the smooth function of `RealSheets`. The second matrix is exactly `scaled z (-1)`. The formula retains the group Haar normalization. Passing to the compatible quotient also requires division by the torus volume.

For the first integral the trace determines the second diagonal entry and the determinant fixes the lower left entry to $-(x^2-db^2)/y$ for upper right entry $y$. The first row of the conjugate has $x=bA$ and $y=bY$ in the plane coordinates $(A,\log Y)$. Properness of the orbit map gives integrability after pullback. Applying the plane measure identity and the signed Jacobian formula gives $C_\mu(d)/|b|$ times the integral of the sheet with sign $\operatorname{sgn}(b)$. Inverting $z$ keeps $a$ and negates $b$, interchanging sheets. The two cases for the sign of $b$ now give the stated difference.
