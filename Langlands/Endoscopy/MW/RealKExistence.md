# Existence of real K-spaces

`Langlands.Endoscopy.MW.RealKExistenceStatement` states the following
consequences of the real K-space construction of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, pp. 15–17.

1. For a component over $\mathbb R$ the image of the simply connected
   cohomology in $H^1(\mathbb R,G)$ is finite. Here `FixedClasses` uses
   the identity automorphism, so every projected class is fixed.
2. An ordinary K-group can contain any prescribed component, including
   its derived inclusion and its simply connected cover.
3. In particular, each connected reductive real group occurs in an ordinary
   K-group.
4. For every such group $G$ and real group automorphism $\theta$, there is
   a real `KSpace` with a component whose group is $G$ and whose automorphism
   transports to $\theta$ along this equality. This models the twisted
   space in the coordinates of a chosen rational origin.

The last assertion is the geometric existence part of the construction.
The statement imposes no finite order condition on the outer action and
contains no choice of a character or a dual cohomology class.
