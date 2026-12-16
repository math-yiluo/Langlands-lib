# Lifting vectors to weighted congruence isometries

Let $e_1=(1,0,0)$, $e_2=(0,1,0)$ and $L=$ `frameCongruenceLattice` for
a symmetric coefficient $a$ and additive level $I$ satisfying
`IsFrameCongruenceLevel`. Two explicit lifts to `frameCongruenceSubgroup`
come from the hyperbolic pivot and the rank-one reflection.

For `lift_frameCongruence_middle`, suppose $v-e_2\in L$ and the Hermitian
value of $v=(x,y,z)$ is zero. If $y$ is a unit with $y^{-1}-1\in I$,
`frameChartIsometry` at parameter zero takes $e_2$ to $v$. Its first and
last columns pass the displacement tests because $σ(x)a\in I$ and
$σ(y^{-1})-1\in I$.

For `lift_frameCongruence_first`, suppose $v-e_1\in L$ and the value of $v$
is $a$. With $u=e_1+v$ the divisor `frameFirstLiftDivisor` is

$$d=\langle u,e_1\rangle = 2a+σ(v_1-1)a.$$

Assume $d$ is a unit and $i d^{-1}j\in I$ for all $i,j\in I$.
The identity $d+σ(d)=\langle u,u\rangle$ makes `frameReflectionUnitary`
available. It sends $e_1$ to $-v$, so composing it on the input side with
the sign change of the line sends $e_1$ to $v$. For the other columns,
$\langle u,e_k\rangle\in I$ and $a u_1-d\in I$. Writing $a u_1$ as
$d+(a u_1-d)$ now proves the weighted displacement condition directly
from the hypothesis on $i d^{-1}j$.
