# Finite vectors for the sequence action

Use the hyperplane inclusion and weight denominator of `VoganHyperplaneAction`. On sequences with values in the pair module $W$ set
$$
(\rho(k) f)_n=\chi(k)^n k f_n,
$$
where $\chi(k)\operatorname{Ad}(k)Y=Y$. With finite-dimensional ambient Lie algebra, `Hyperplane.coinduced` puts a pair module structure on the vectors with finite-dimensional group orbit span for this action.

Covariance with the Lie action follows by induction on the coordinate, using the scaling of $Y$ and its bracket with other Lie elements. Hence Lie translates of a finite vector are finite by the finite-dimensional family of operators criterion. If $[Y,i(x)]=cY$, the action in coordinate $n$ of $i(x)$ is the action of $x$ on $W$ plus $nc$ times the identity. For a tangent curve with this tangent, $c$ is the derivative of $\chi$ at zero along the curve. The product rule gives precisely the required differential in every coordinate.

This internal construction adapts the evaluation argument of `VoganHomDifferential` to sequences. The coordinate functionals followed by linear forms on $W$ separate vectors. On the finite-dimensional span of the orbit together with the proposed derivative they therefore span the dual. This gives the required continuity and derivative tests for arbitrary linear functionals.
