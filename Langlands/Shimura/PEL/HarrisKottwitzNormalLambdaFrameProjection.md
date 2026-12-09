# Projecting a generic normal transport frame

`cmHarrisTransportFrameLambdaLift` carries a source lift of a scaled transporter
to the single-place coefficient cover of the trait. The comparison with the full
tame cover first identifies the generic rational level with the corresponding
hyperspecial product. The quotient on the tame residual group then forgets to
the single-place congruence level.

`cmHarrisTransportFrameLambdaLift_fst` computes the projection to the covering
scheme. If the chart factors through a hyperspecial product level, a tame map
from that level to the single-place level gives the same projection whenever it
has the translating element of the original leg. The computation uses
`cmHarrisTransportFrameLift_toSource_fst` and the generic-fibre comparison on the
full cover. Naturality moves the represented tame maps to the generic tower,
where the two composites have the same endpoints and translating element.
