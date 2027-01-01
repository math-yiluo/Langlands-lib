# Descent of a norm diagram at a fixed point

`Langlands.Endoscopy.MW.LeviFixedDescentStatement` supplies a descent
hypothesis used in rational Levi matching, in the setting of Mœglin and
Waldspurger, volume 1, I.3.1 and I.3.3, page 60 after (1).

Take a geometric norm chart $N$ with identity target twist and an induced
endoscopic space $T$ whose norm is independent of the pinned origin.
Assume the `SpaceNorm.GaloisSquare` condition for every Galois element.
This condition provides corrections transporting the two torus coordinates
of each parameter to the two coordinates of a common new parameter.

For any fixed point of $T$ and norm data $D$ satisfying `SpaceNorm.AtFixed`
at that point, `LeviNorm.Descends` holds for the chart of $D$. Thus each
Galois element carries the diagram to itself by multiplicative equivalences
on both torus point groups and inner corrections on the two groups, with
the origins translated by one parameter and its norm. This is a conditional
statement at each fixed point and allows an empty fixed locus.
