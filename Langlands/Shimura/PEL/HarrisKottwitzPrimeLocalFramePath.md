# Path transport of localized Harris frames

`AwayFrame.pathEquiv` transports a Weil-compatible frame of a prime-local Harris tuple along a finite étale path between two geometric points of the test scheme. The corresponding formula `AwayFrame.pathEquiv_apply` identifies its underlying map with postcomposition by away Tate transport.

The away Tate transport commutes with the rational algebra action. The index of every retained torsion group is invertible on a prime-local test, so the corresponding roots-of-unity groups give finite étale transport on the twist. The geometric Weil pairing commutes with these two transports. Naturality of rational Tate transport for rationalized homomorphisms gives the same identity for the pullback along the localized polarization. The simultaneous transport of the Tate module and the twist then preserves the frame condition.

The construction gives the geometric transport used in the formulation of prime-to-residue-characteristic level in Kottwitz, *Points on some Shimura varieties over finite fields*, §5, and Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.4.3.
