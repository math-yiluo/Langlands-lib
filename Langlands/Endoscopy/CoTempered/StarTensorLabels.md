# Identifying the two labels of a Levi constituent

`StarTensorLabelsStatement` concerns a Levi identified by `L.equiv` with a product of a general linear group and the group at a residual table index. Take irreducible smooth general linear representations $ρ,ρ'$ of the same rank and residual irreducible classes $σ,τ$. Write $V_σ,V_τ$ for the chosen models of these classes. Then

$$
 L^*(ρ\boxtimes V_σ)\simeq L^*(ρ'\boxtimes V_τ)
 \quad\Longleftrightarrow\quad ρ\simeq ρ'\ \text{ and }\ σ=τ,
$$

where $L^*$ denotes pullback by `L.equiv`. Equivalences here are linear equivalences intertwining the group actions. The equality on the right is equality of classes, so it does not depend on identifying vector spaces of two arbitrary representatives.

This is an auxiliary step for reading multiplicities in the Jacquet calculations of AGIKMS (arXiv 2410.13504v3, §7 and Appendix C). A constituent contributes to the projected count precisely when both of its labels match. The statement uses irreducibility and does not require a choice of geometric filtration.
