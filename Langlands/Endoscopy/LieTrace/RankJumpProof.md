# Proof of the rank increase

The auxiliary result `eventually_adjointRange_compl` uses the surjection
$A(z)\colon L\times W\to L$ given by $A(y)(v,u)=[y,v]+u$ at $y=z$.
Choose a linear right inverse $R$ there. The matrix of $A(y)R$ in a fixed
basis depends continuously on $y$, since each column is the sum of a linear
function of $y$ and a constant. The determinant equals one at $z$, so it
stays nonzero nearby. Hence $A(y)$ remains surjective. Applying the dimension
formula for a sum of subspaces to $\operatorname{im}(\operatorname{ad}y)$
and $W$ shows that the rank is at least that at $z$. If it is at most the
base rank, the intersection has dimension zero and the sum is direct.

In `rankJump` pull back the resulting neighborhood by $w\mapsto z+w$.
Given a second triple $(h',z+w,f')$, the bracket relations give

$$
[z+w,h-h']=2(z+w)-[h,z+w]=2w-[h,w].
$$

The last vector belongs to $W$ by stability. If the rank had not increased,
directness would force $[h,w]=2w$, contradicting the assumptions on $W$
and the nonvanishing of $w$.
