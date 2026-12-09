# Base change at agreement points of a correspondence

At a map into a correspondence where the two legs agree, their inverse images on the point source have a canonical comparison. `agreementPointOperator` composes that comparison with the pullback of the coefficient map. `agreementPointPullbackIso` compares this coefficient diagram with the one from a commuting diagram of target, correspondence and point maps.

The proof of `agreementPointOperator_baseChange` pastes the inverse-image comparison squares for each leg and the point. The equality of the legs gives the same comparison for the pasted squares, and naturality moves the coefficient map through the point comparison. If the point sources are isomorphic, `sectionsPullbackIso` then compares the sections diagrams. The isomorphism after taking limits and extending scalars intertwines the endomorphisms, giving `agreementPointTrace_baseChange`.
