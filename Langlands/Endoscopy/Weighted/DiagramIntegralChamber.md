# Choosing a rational Borel through the integral torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
p. 142 and §5.4, p. 153, chooses a rational Borel pair compatible with
the hyperspecial position and then works inside the given parabolic.
`DiagramIntegralChamberStatement` makes the choice for a prescribed torus,
with the parabolic specified by a rational cocharacter ν of that torus.

Let D have a reductive integral model N over a characteristic zero
nonarchimedean local field F. Let t embed a maximally split maximal torus
T in D with a reductive model Q mapping to N. The result states that D is
quasi-split and T splits over the maximal unramified extension. For every ν
there is a rational cocharacter `reg` of T whose dynamic parabolic is a
geometric Borel defined over F. It contains T and lies in the dynamic
parabolic of ν. In particular the choice ν = 0 imposes no parabolic
restriction.

The torus of the resulting `GaloisPinningData` over the separable closure
is identified with the original T by an isomorphism over F respecting
its inclusion into D. On absolute roots the Galois action agrees with the
star action. The simple roots have strictly positive value on `reg` and
nonnegative value on ν after the indicated transport and base change.
This records a rational chamber and retains the torus with its prescribed
integral position. There is no assertion about integral extension of the
root vectors of the pinning.
