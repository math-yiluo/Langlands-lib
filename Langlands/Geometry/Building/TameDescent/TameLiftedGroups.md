# Positive-depth tame descent in unramified apartment lifts

`TameLiftedGroupsStatement` formulates the group comparison needed when the
smooth Moy–Prasad models are characterized by integral points over maximal
unramified extensions. It is a derived formulation of the building and group
comparisons of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§12.9.1, Theorem 12.9.2 and Proposition 12.9.4, pp. 463–465, using the
unramified description of the groups in §9.8.2. The concave functions here
are constant of strictly positive depth.

Take a valid KP building assignment satisfying unramified descent. Let
$l/F$ be a finite Galois extension of nonarchimedean local fields with
compatible valuations and ramification index $e$ prime to the residue
characteristic of $F$. Write $K=F^{\rm nr}$ and $L=l^{\rm nr}$ for the
inertia fixed fields. The two towers through $l$ and through $K$ have the
same map $F\to L$. Assume that $L/K$ is cyclic Galois of degree $e$ and
that the normalized order of $L$ restricts to $e$ times that of $K$.
This accounts for the change from depth $r$ to depth $er$.

For an affine connected reductive $F$-group $G$, fix a Galois building
action and a tame descent embedding $\iota$ for this action. Write a pair
of corresponding building points as $g\cdot x$ and $h\cdot z$, with $x,z$
in the respective apartments and $g\in G(F)$, $h\in G(l)$. Choose a
comparison torus and an unramified apartment lift on each side. At the
lifts of $x,z$ take the minimal congruent Moy–Prasad groups at $r,er$
respectively, for any $r>0$. Conjugate the first by $g_K$ to obtain
$M\subset G(K)$. For the second, `liftedTameIso` conjugates by $h_L$ and
then identifies $(G_l)_L$ with $(G_K)_L$ via $G_L$, giving
$N\subset (G_K)(L)$.

The two conclusions are that the preimage of $N$ along $G(K)\to (G_K)(L)$
is $M$, and that every coefficient automorphism in $\operatorname{Gal}(L/K)$
preserves $N$. The lifts are independent and the formulation permits an
increase in split rank. It makes no assertion about Lie algebras.
