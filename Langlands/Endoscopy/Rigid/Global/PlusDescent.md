# Descent of a specified character to the plus center

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §4.2, chooses a particular point in the
dual torus for \(\bar H=H/Z_{\rm der}\). The calculation here explains
why a character with the required restriction gives a point of the plus
center. It works for any valid finite central quotient \(H\to\bar H\)
in characteristic zero over a separable closure.

Choose compatible maximal tori \(T\to\bar T\). Write \(Y,\bar Y\) for
their geometric cocharacter lattices. `project` is the projection onto
the algebraic fundamental group, including change to the default
presentation. `plusProject` for the target composes this with the quotient
by the image of \(I\pi_1(H)\), where \(I\) is the augmentation ideal.
Both projections are surjective. Their compatibility with the torus map
follows by computing the induced map on representatives and changing
presentations.

Let \(t\) be a character of \(\bar Y\) whose pullback to \(Y\) is induced
by a Galois-fixed character \(\chi\) of \(\pi_1(H)\).
`lift_coroot` compares the simply connected covers of the two derived
groups and their inverse image tori. Every element of the target coroot
image therefore lifts to the source coroot image. It follows that \(t\)
kills the target coroot image and descends to a character of
\(\pi_1(\bar H)\) restricting to \(\chi\). Equivariance of the fundamental
group map and invariance of \(\chi\) show that this character kills the
image of \(I\pi_1(H)\).

`existsUnique_plus` gives the resulting point of \(Z(\widehat{\bar H})^+\)
with ordinary image \(\chi\). Uniqueness is for the prescribed \(t\),
by surjectivity of `plusProject`. The ordinary image alone need not
determine the refinement.
