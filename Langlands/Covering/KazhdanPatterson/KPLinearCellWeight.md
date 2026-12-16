# Evaluation of projected linear cuspidal weights

Let $V$ be the selected finite places and $U\subseteq V$ the auxiliary places where cell projections prescribe a Satake parameter $a_p$. Take a bi-invariant test at each level $J_p$. `KPLinearCellValues` asks for the ordinary trace assertion of `IsKPFiniteCellProjection` at the auxiliary places, with the completion Haar measures. At each such place only the local image of `kpLinearFixedType` is tested. This image is finite for compact open levels and an irreducible unitary type by `finite_kpLinearLocalObject_image`.

`kpLinearRestrictedWeight_cells` evaluates the restricted weight for any linear cuspidal index $S$ of the specified archimedean type. It is zero unless $S$ belongs to `kpLinearFixedType` and every auxiliary local object has spherical spectrum $a_p$. Under those conditions it equals
$$
\left(\prod_{p\in U}\mu_p(I_p)\right)
\left(\prod_{p\in V\setminus U}\Theta_{S,p}(f_p)\right)
\operatorname{tr}(A_S(g)),
$$
where $I_p$ is the singleton Levi congruence subgroup and $A_S$ is the linear infinite operator. This uses the tests as supplied, without any further scaling.

The support and label conditions follow from the restricted weight identities. On that support the weight factors through `kpLinearModel`. By the trace formula on fixed vectors, a nonzero character value on a bi-invariant test implies a nonzero fixed vector. Hence a nonzero finite product puts the index in the set used to choose the competitors. `kpCellProduct` then splits the product over $U$ and its complement and uses the prescribed values. Failure of any parameter condition gives a zero factor. The argument also covers empty $U$.
