# Conjugation and étale descent of rational algebra actions

An actual isomorphism gives conjugation of rational endomorphisms by its
rationalization. Additivity and rational linearity of composition make this
an isomorphism of rational algebras. The comparison respects base change by
functoriality of rational Hom. A commuting square transports an intertwining
equation for two endomorphisms to the equation for their conjugates, by
composition and cancellation of the rational isomorphisms.

`descendRationalAlgebraAction` starts with an abelian scheme `B` over a
connected locally Noetherian scheme `S` on which all positive integers are
units. The given actions of a rational algebra are on the pullbacks of `B`
along a jointly surjective étale family of connected locally Noetherian
schemes. On every connected locally Noetherian common test whose composites
to `S` agree, the two actions intertwine via `baseChangeSquareIso` for `B`.

The construction applies the supplied `ConnectedEtaleRationalHomDescentStatement`
to the local endomorphisms for each algebra element. Injectivity of rational
endomorphism pullback to one chosen chart reflects preservation of addition,
multiplication, the unit, zero and rational scalars. The resulting map is a
unital rational algebra action on `B` whose pullback is the given action on
every chart.
