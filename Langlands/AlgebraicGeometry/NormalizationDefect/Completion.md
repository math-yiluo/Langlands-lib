# Normalization over the completed local base

`Defect.normalization_completed` treats a finite cover of a Noetherian
scheme of dimension at most one. Given a curve normalization of the cover
and a local spectrum mapping to the base by completion at the image of
its closed point, any Cartesian base change of the normalization along
this map is again a curve normalization. The result allows an arbitrary
identification of the completed ring compatible with the local map. This
is a geometric ingredient for comparing normalization quotients on formal
discs.

The proof first restricts the normal source to the local base. The map to
the original normal scheme is a flat preimmersion and thus preserves
normality. The local model is finite over a local ring of dimension at most
one. Every stalk therefore has dimension at most one, so the regularity in
codimension one from Serre's normality criterion gives regularity
everywhere. Since the finite map is proper, `isRegular_pullback_completion_iff`
transfers regularity to the completed base. This gives normality after the
chosen identification of the completion.

The map from the completed local spectrum is flat. Its base changes on
the cover and on the normalization send generic points to generic points.
Consequently the original isomorphism open remains dense on both sides,
and the isomorphism there pulls back. Finiteness is also preserved by
base change. These are the clauses of `IsCurveNormalization`.
