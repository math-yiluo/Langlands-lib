# A rational parabolic model with its radical and twisted actions

Fix a connected reductive group $G$ over a field, a cocharacter $ψ$ of $G$
and a specified embedding $i:M→G$ representing its centralizer.
`TwistedParabolicModelStatement` asks for the following enhancement of the
`FixedLeviParabolicModel` construction. Retain the parabolic $P$, its
embedding $p:P→G$, and the rational Levi $l:M→P$ with $p∘l=i$. Choose a
geometric unipotent radical $r:U→P$, affine and locally of finite type over
the field, for which multiplication gives an isomorphism $M×U≃P$ and
$p∘r$ represents the dynamic unipotent subgroup of $ψ$.

Each automorphism of $G$ fixing $ψ$ must induce an automorphism of $U$
intertwining the inclusion $p∘r$. This last requirement is motivated by the
`action` and `square` fields of `LeviCoordinates` when the automorphisms are
twisted adjoint actions. The assertion concerns schemes and holds no point
chart, compact subgroup or measure data.
