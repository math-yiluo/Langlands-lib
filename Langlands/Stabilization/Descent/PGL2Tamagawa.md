# Tamagawa factors for the projective involution

`PGL2TamagawaStatement` specializes the definition recalled in
Mœglin–Waldspurger, vol. 2, VII.3.2 (p. 789, referring to VI.5.1) and used in
VII.4.1–2 (pp. 795–798). It uses the component group and localization kernel
of `Coefficient.tauOne`. It asks for existence of the four character models,
then computes the two orders and the quotient in any of these coordinates.
It does not require a choice of measures or construct an adelic quotient.

## Character modules

The centre of the dual of split $\mathrm{PGL}_2$ is $\mu_2$, with character
module $\mathbb Z/2$ and trivial action. Put $E=\mathbb Q(i)$, $i^2=-1$.
The neutral torus is $T=(\operatorname{Res}_{E/\mathbb Q}\mathbb G_m)/\mathbb G_m$.
Its cocharacters are $\mathbb Z^2/\mathbb Z(1,1)$, identified with $\mathbb Z$
by the difference of coordinates. Galois interchanges the two coordinates
exactly when it moves $i$. Thus the character module of the dual of $T$ is
the sign lattice. These are `AmbientCharacters` and `TorusCharacters`.

In the scalar extension, the dual centres for $\mathbb G_m$ and
$\mathrm{GL}_2$ both have the rank-one trivial lattice. For the commutant
of $M$ upstairs, $\operatorname{Res}_{E/\mathbb Q}\mathbb G_m$, the lattice
is the two-coordinate permutation module. `InducedCharacters` allows these
two cases.

The four modules have cyclic Galois image and open kernel. In particular
`Coefficient.KerOneStatement` gives a trivial localization kernel. In the
first two cases the fixed dual has just the two signs as complex points,
so it has two components. In the other two cases it is a connected copy of
$\mathbb C^\times$. This predicts $\tau(G)=\tau(T)=2$ and Tamagawa number
one for each of the three groups in the scalar calculation upstairs and in
the kernel.

## Use with the split height

In the coordinates of VII.4.1(3) the volume is $\tau'=\tau/\operatorname{covol}$.
Downstairs there is no split direction. Normalize the scalar height so that
its integral lattice has covolume one. Both determinant and norm restrict
on the scalar to $c\mapsto c^2$. In each of the two groups upstairs the
integral lattice in the scalar height coordinate is therefore
$\tfrac12\mathbb Z$. The compatible volumes are two upstairs and one on
the scalar group. This last conversion explains how to use the orders
computed here. It is separate from the character assertion.
