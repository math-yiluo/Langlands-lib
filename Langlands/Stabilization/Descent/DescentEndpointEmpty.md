# The transfer at an occurrence with no relevant profile

In MW VII.5.6, pp. 822–823, one first removes the case where the set
of relevant double classes is empty at some place of $V$. The product
calculation in VII.5.9, pp. 831–832, then has local representatives
available. `DescentEndpointEmptyStatement` gives the vanishing step for
each summand and describes its use in the centralizer covering.

For an occurrence `h`, a profile is a tuple of local classes belonging
to `B.Y.A h` at every place. Such a tuple can be chosen exactly when
each `DescentIndividual.Relevant B.Y h a` is inhabited. This includes
the empty product, which has its empty tuple.

Fix a triple `t` above `h`. Its child and parameter are the index
`j := L.q t.val.1` and the class `y := t.val.2.val.classOf`. The
geometric input `LocalRelevance` specializes the implication of
VII.5.4 used on p. 823. For a proper term one has a child class `Q`
over `y` at the places of $V$. If `Q` has an ambient correspondent,
there must be a relevant class at every place of $V$. For the principal
index one requires this local relevance directly. The statement does
not construct these geometric data.

If there is no profile, the principal case is excluded. In the proper
case there is no correspondent of `Q`. The empty regular rows in
`Term.Germs` force every transferred test to vanish as a stable germ
at `Q`, by the transfer argument of `TransferSupportProof`. The child
parameter is eligible by the definition of `L.Triple p`. Thus
`DescentGerms` gives both convergence of insertion to that germ and
support of the stable unipotent functional at the identity. This gives
`ZeroTransfer` and annihilates the descended test. In particular
`L.contribution p t.val` vanishes as a distribution, before introducing
any nonstandard test pair or choosing a branch.

For the covering formulation fix a row `r` with its pair of tests zero.
Assume the centralizer data `CoveringApplication.Central` for the zero
parent test. The same data work at every `f` because `Model.Matches`
can take zero for both the stable representative and the raw test.
Its evaluation condition is precisely the vanishing on inserted rows.
This retains the actual transfer of `f` and all scalar and component
data. It requires neither a cost bound nor nonempty local branches.
