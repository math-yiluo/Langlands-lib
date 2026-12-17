# Split coordinates for the twisted stabilizers

These coordinate formulas prepare the change of base in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.1. In a frame of the étale
torsor the group points of the twist are identified multiplicatively
with the points of the split group on the same scheme over the ground
field. `splitGroupFrame` composes the slice adjunction with the group
chart. The group and Lie frames commute with restriction, and changing
the frame by a constant acts by the original group automorphism and its
differential, respectively. For the latter identity the proof cancels the
relative Lie chart and uses its naturality.

`splitLieFrame_adjoint` intertwines the adjoint actions by applying the
adjoint identities of the two successive Lie charts. Given the descended
characteristic map and section in a `KostantPair`, the retraction to the
section also commutes with the frames. Thus a point fixes the Kostant
representative exactly when its split coordinate does. All equalities
are on arbitrary framed test schemes.
