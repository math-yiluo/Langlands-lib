# Finite-level triviality of the rank-two Gauss inducing character

The finite-level condition in Kazhdan and Patterson's *Metaplectic forms*, §II.3, p. 128, requires the inducing character to be trivial on the trace of the lifted levels in the power center. `KPRankTwoAdelicCoverData.gaussInducingCharacter_tame` proves this at each finite place outside \(S\) for the Gauss inducing twist of a character that kills the tame box.

The single-place representative of an element of the tame level belongs to that box. If the element embeds into the power center, its diagonal entries are local \(n\)-th powers. Integrality of the projection and of its inverse makes each entry an integral unit. The corresponding diagonal idèles have norm one, and their components at \(S\) and infinity are one. Thus both the norm factor and the descended Gauss character take the value one in the inducing twist.

`KPRankTwoAdelicCoverData.exists_trivialOnGaussInducingLevels_depth` combines this with the depth bound at the places of \(S\) for a continuous character. This gives triviality at all finite places when the Kubota levels at \(S\) have sufficiently deep local ideals.
