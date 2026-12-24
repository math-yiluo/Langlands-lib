# The inner radical as a topological model of the wall quotient

Let $Q$ and $P$ be refinements of a parabolic $L$ by $T$ and $T^{\mathrm{op}}$ in its zero Levi. For the representative one, the integration domain is the space of left cosets of $N_P\cap N_Q$ in $N_Q$. `Refines.quotientHomeo` identifies it with $N_T$ by sending each inner element to its class.

The refinement formula expresses every $u\in N_Q$ as $y n$ for $y\in N_T$ and $n\in N_L$. `Refines.project` takes the factor $y$. It agrees in the ambient group with the Levi projection of $L$ and therefore is multiplicative and continuous. On $N_P\cap N_Q$ the same Levi projection also lies in $N_{T^{\mathrm{op}}}$. Its intersection with $N_T$ is trivial by the opposite cell calculation. The projection thus descends to a continuous map on the quotient. Its restriction to inner representatives recovers them, and those representatives cover the domain by `Refines.represents`.
