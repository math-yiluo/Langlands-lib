# Descent of the Paley–Wiener homeomorphism

`PW.CentralDescentStatement` isolates the diagram argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.6, pp. 439–440. It uses `GeometricTransfer.ArchOrbital` for topological spaces of tests and their quotients by the joint kernel of the orbital evaluations. The formulation is in scalar coordinates after a choice of measures.

The two products of Paley–Wiener spaces are indexed by corresponding Levis. At each Levi a `CentralSplit` gives the embedded indices and extra central variables upstairs. `Levi.centralPoint` embeds a downstairs evaluation by setting these extra variables to zero. `Levi.CentralCompatible` says that whenever the values of a downstairs family are the restrictions of an upstairs family, applying the same Weyl element preserves this relation. For continuous linear actions of a finite group with this property, restriction on the fixed spaces is continuous and admits a continuous linear right inverse. The latter can be obtained by averaging a section over the group.

Let $A$ denote the downstairs orbital data and $B$ the upstairs data. Assume a continuous linear pushforward $p$ on tests with a continuous linear section and an upstairs linear homeomorphism $e$ from the orbital quotient onto the fixed space. The downstairs scalar transform $t$ on tests has two requirements.

* Its common zero set equals the kernel of the projection to the orbital quotient.
* On the pushforward of any test upstairs it agrees with restricting the values of $e$ applied to that test's orbital class.

The statement gives a continuous linear pushforward $q$ on orbital quotients and a downstairs linear homeomorphism $d$ realizing $t$ on all tests. For the fixed-space restriction $D$ and section $U$, it gives $d q = D e$ and $d^{-1}=q e^{-1} U$. In particular, the hypotheses on $t$ do not include Paley–Wiener estimates, continuity or surjectivity. The geometric construction of $p$, the character identity and the detection of orbital classes by the characters are separate inputs to this reduction.
