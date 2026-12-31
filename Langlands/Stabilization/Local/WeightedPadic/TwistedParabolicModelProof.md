# Realization of a parabolic model with twisted actions

`twistedParabolicModel` uses `fixedLeviParabolicModel` to keep the prescribed
Levi embedding. The definition of a rational Levi supplies a geometric
unipotent radical and the multiplication isomorphism. Its composite embedding
is closed, giving affineness and local finite type. The theorem
`Dynamic.range_comp_radical_eq_unipotent_of_reductive` identifies its image
on every test scheme with the dynamic unipotent subgroup.

If $σ$ fixes the cocharacter, so does its inverse. Dynamic functoriality
therefore identifies the unipotent subgroup with its inverse image under
$σ^{-1}$. Postcomposing the radical embedding by $σ$ gives another
representative of the same subgroup functor. The canonical isomorphism
between the representatives gives the required action on the radical.
