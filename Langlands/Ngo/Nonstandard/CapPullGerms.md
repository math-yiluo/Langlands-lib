# Pullback of germs and equivariant cap operators

`capSections.PullsGerms g θ` describes a comparison of geometric fibres over a morphism of schemes. For each pointed pro-étale neighbourhood of the target point, there must be a lift to the base-changed neighbourhood such that $θ$ carries a germ to the germ of the pulled section. The same lift must work for every module and section on that neighbourhood.

Over Noetherian bases, `PullsGerms.tensors` shows that such a comparison respects elementary tensors in geometric fibres. Represent both input germs on a common pointed neighbourhood. Apply the germ formula for the ordinary pairing there and at the chosen lift. The identity on sections from `pullSection_tensor_apply` identifies the resulting sections before taking germs.

For the degree minus one action motivated by Ngô, §§7.4.6–7.4.9 and Proposition 7.7.4, `derivedCap.HasCapLiftsAt.equivariant_of_germs` combines this calculation with `derivedCap.preservesPairing`. It gives equivariant local representatives assuming the local lifting property at the source point, a comparison transporting germs over the specified target point, and the open immersion or heart and simple boundary conditions. The given action must commute with the specified symmetries and realize the exterior generators on the original stalk. The existence of these geometric data remains a hypothesis.
