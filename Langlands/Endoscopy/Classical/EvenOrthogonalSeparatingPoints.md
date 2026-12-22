# Separating the common and terminal orthogonal spaces

In `EvenOrthogonal.MatrixModel.Separation` let $B$ denote the symmetric form in the even orthogonal flag coordinates over a field of characteristic zero. The following constructions supply rational elements for distinguishing standard stabilizers inside the special orthogonal group. They use the shear method of `EvenOrthogonalStandardFlagProof`, extended to a direction of possibly nonzero norm.

For an isotropic vector $v$ and $y$ orthogonal to $v$, `shift_exists` squares the linear map
$$
x\longmapsto x+2B(x,v)y-\big(2B(x,y)+2B(y,y)B(x,v)\big)v.
$$
Expansion proves preservation of $B$. The square has determinant one since the determinant of an isometry is a sign. Its action is
$$
x\longmapsto x+4B(x,v)y-\big(4B(x,y)+8B(x,v)B(y,y)\big)v.
$$

* `commonPoint d i` takes $v=f_i$ and $y=e_{i+1}$ when that vector exists. At the last index it uses the first coordinate vector of the binary plane. The new coordinate in the image of $e_i$ rules out preservation of the space of dimension $i+1$. The action on generators proves preservation of every other common space. When $i+1<m$, determinant one and preservation of the last common space imply preservation of both completions if they exist.
* For $m>0$ and $z^2=d$, `terminalPoint d hm z` takes $v=f_{m-1}$ and $y=(-z,1)$ in the binary plane. It fixes the common spaces of dimension strictly less than $m$ and preserves the completion through $y$ by total isotropy. Preservation of the other completion would put $y$ in it, since the last common generator moves by $4y$. Equal dimensions would then force equality of the two completions, contradicting `flagStatement`.
