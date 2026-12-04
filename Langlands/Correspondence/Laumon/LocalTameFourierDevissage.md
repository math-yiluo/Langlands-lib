# Dévissage of tame local Fourier stalks

Laumon (1987), (2.5.1)–(2.5.3), pp. 165–167, passes from tame character
calculations to tame representations using exactness of the local Fourier
functors. `TameLocalFourierStalkExactness` expresses the needed exactness
on the three degree-one stalks of tame lisse inputs. Its maps are
`localFourierStalkMap` applied to the maps of inputs in degree zero
(`localFourierLisseMap`). By `localFourierStalkMap_wild_equivariant`
from `LocalFourierStalkEquivariance`, these maps intertwine wild inertia
(`localFourierLisseMap_wild_equivariant`).

`HasTameLocalFourierStalk` says that a stalk is finite, has the desired
rank, and has trivial wild action. The rank is that of the geometric
generic input for the first two phases and zero for the third phase.
The output rank uses the field of coefficient-ring global sections,
identified with \(\overline{\mathbf Q}_{\ell}\) by `constRingHom`.

`hasTameLocalFourierStalk_of_rank_zero` uses faithfulness of field
monodromy to see that the input sheaf is zero. The sequence formed by the
identity of that sheaf twice is then short exact. Exactness makes the
stalk map of the identity injective and exact with itself, so the output
stalk is zero.
`hasTameLocalFourierStalk_of_shortExact` uses geometric stalk
exactness to add input ranks and Fourier stalk exactness to add output
ranks and prove finiteness. It assumes that each wild operator on the
middle stalk has finite order. Since the Fourier stalk maps intertwine
wild inertia, each wild operator acts identically on the image and
quotient. The finite-order calculation in `FiniteOrderOnExtension`
then forces it to act identically on the middle stalk.
