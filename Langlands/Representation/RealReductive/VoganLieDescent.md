# A highest weight alternative from an opposite-root flag

Let $j:Q\to L$ embed a smaller Lie algebra, with split Cartan $H$ in $Q$
and positive system given by a real-regular $Y\in H$. An `OppositeFlag`
starts with the image of the Cartan and the opposite roots and ends with
an algebra containing all negative eigenspaces of $\operatorname{ad}(jX)$,
where $X\in H$. A linear projection $p$ to $H$ kills these eigenspaces,
the opposite roots, and brackets in the final algebra. The quotient weights
of the flag are pulled back along $p$ from a list $l$ of forms on $H$.

`OppositeFlag.shifted_highest` assumes a locally finite restriction with a
unitary form compatible with the Cartan and $Y$, and an ambient central
character with a parameter satisfying `ImaginaryOnDerived`. Assume further
that $L$ has central radical, $jX$ belongs to the derived algebra, and a
basis diagonalizes its adjoint action with real eigenvalues $d_a$.
If $\mu$ is a highest weight and
$$\operatorname{Re}((\mu+\textstyle\sum l)(X))+
\tfrac12\sum_a\max(d_a,0)\ne 0,$$
then there are a nonempty sublist $s$ of $l$, a highest weight $\mu'$ and a
Weyl element $w$ such that
$$w(\mu'+\rho_Y)=\mu+\textstyle\sum s+\rho_Y.$$

The proof chooses a free resolution. If there is no such sublist, the Weyl
constraint in `VoganLieWeyl` implies acyclicity on the initial algebra at
every nonempty sublist shift. A highest vector gives nonzero cohomology at
the unshifted weight by the unitary pairing. `flag_transfer` propagates this
nonvanishing to the full shift on the final algebra, contradicting
`real_shift_zero_of_basis`. This internal argument retains the multiplicities
of the quotient weights by using lists throughout.
