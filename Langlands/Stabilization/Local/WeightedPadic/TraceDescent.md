# Descent by diagonal terms

`extend_cyclic_insertion` treats admissible representations $\pi_i$ whose
group algebra modules are semisimple and Noetherian. Fix endomorphisms $A_i$
and linear maps $J_i$ out of the endomorphism spaces, all with values in the
same vector space. Suppose that for ordinary intertwiners $f:\pi_j\to\pi_i$
and $t:\pi_i\to\pi_j$ one has

$$ J_i(ftA_i)=J_j(tA_i f). $$

The conclusion is a linear map on distributions taking $D_{\pi_i}(A_i)$ to
$J_i(A_i)$ for every $i$. It need not be unique on this larger space.

Form the quotient of the family of all irreducible subrepresentations by
equivalence. For a selected representative $\rho\subseteq\pi_j$, write $e$
for the inclusion and choose an equivariant retraction $p$ by the extension
property of semisimple modules. Prescribe $B\mapsto J_j(eBp)$ at $\rho$.
[Separation of insertions](TraceSeparation.md) gives one linear map taking
all $D_\rho(B)$ to these values.

Resolve the identity on $\pi_i$ as a finite sum $\sum_l u_l v_l$, transporting
each summand to its chosen representative. The diagonal trace formula gives
the sum of $D_{\rho_l}(v_l A_i u_l)$. For a term in this sum apply the assumed
cyclicity with $f=u_lp$ and $t=ev_l$. Since $pe=1$, its prescribed value is
$J_i(u_l v_l A_i)$. Adding the terms gives $J_i(A_i)$ by linearity.
