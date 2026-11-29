# Invariant ideals from schematic closure

Let an invariant quasi-compact open of a group scheme with Čech descent
data have a cartesian quotient along a flat cover. A closed subscheme of
the quotient pulls back to a closed subscheme of the open. The ideal of
its schematic closure in the group is invariant.

In the cartesian square of a flat base change, paste the square for the
closed subscheme associated to a pulled-back ideal. Flat base change of
kernel ideals compares the pushforward and pullback of the ideal along
this square. In particular, applying this to the two restrictions of the
Čech projections compares their pullbacks of the schematic closure.
The two restricted projections have equal composites with the quotient
map, so their pullbacks of the initial ideal agree.

This implements the schematic closure compatibility used for the
divisor in Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5,
proof of Theorem 1 under condition (a), printed p. 160 (PDF p. 167).
The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the
file SHA-256 is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
