# Positivity detected by a translated compact character

`KPCompactCharacterDetectionStatement` applies to an admissible complex representation
of a totally disconnected locally compact Hausdorff group and a Haar measure.
On a character of a compact open subgroup extended by zero the distribution
character is a nonnegative real number. If its value on some left translate of
that test is nonzero, the original value is strictly positive.

`kpCompactCharacterDetection` uses `kpCompactCharacterTrace` to write the value
as the volume of the subgroup times the dimension of the inverse character space.
If this space were zero the integrated action would vanish since its range is
contained in that space. Every left translate then acts by zero, giving zero trace.

This criterion allows a translated test used to isolate an orbit to detect an
untranslated test with positive trace. For use on the covering group,
`kpAffinePullback.character_inter` proves directly that restriction of the
pullback to a compact open subgroup gives a character test on its intersection
with the preimage of the original subgroup. The intersection is open by continuity
and compact as a closed subset of the compact subgroup.
