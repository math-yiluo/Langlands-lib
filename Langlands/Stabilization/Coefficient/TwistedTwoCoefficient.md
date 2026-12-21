# Arthur's twisted coefficient in degree two

`TwistedTwoCoefficientStatement` states the degree-two evaluation on the
representatives of Arthur, *The Endoscopic Classification of Representations*,
§1.2, printed pp. 9–12, using §3.2, (3.2.2), (3.2.4) and (3.2.6), especially
p. 137. Write $N_O+N_S=2$. Since $N_S$ is even, the list on p. 12 gives
exactly the following alternatives.

* For $(N_O,N_S)=(0,2)$ the character is trivial and the dual is
  $\mathrm{Sp}_2(\mathbb C)$. This is the datum `R.D` of the pinned twist.
* For $(N_O,N_S)=(2,0)$ ellipticity requires a nontrivial quadratic
  character. Its kernel $U$ is open of index two in $\Gamma_F$. Conversely
  such a subgroup specifies the character uniquely, by assigning the value
  $-1$ to its other coset. `TwistedTwo.Represents U R D` describes the
  corresponding nonsplit $\mathrm{SO}_2$ datum, in the same ambient model.

The indexing here uses Arthur's list. The statement makes no further
classification claim for arbitrary matrix data. It asserts existence of
an ambient model and the indicated representatives and global data, and
evaluates the coefficient for every such choice. `EvenGLCoordinates` uses
the scalar generator on GL₂ and the sign character on the symplectic
centre. `TwistedTwo.Coordinates` keeps the scalar generator and uses the
first diagonal entry on the dual torus. Its character lattice is $\mathbb Z$
with the sign action of $\Gamma_F/U$. In both cases the projection on
$\Gamma_F$ is the identity, the ambient Galois action is trivial and the
pinned twist acts by negation on the scalar lattice.

## Numerical factors

`TwistedTwo.Values` uses `arthurCoefficient`, with the order of the
**barred** group in (3.2.2). In the two cases the fixed endoscopic signs
lie in the ambient fixed centre, so the relative index is one. The two
localization kernels each have order one. Thus $k=1$ and (3.2.4) reduces
to (3.2.6). The following table gives the orders and values asserted in
Lean. The factor $1/2$ from the ambient twist occurs exactly once.

| Dual group | $\#\pi_0(\kappa)$ | Barred order | Outer order | $\widetilde\iota(2,G)$ |
| --- | ---: | ---: | ---: | ---: |
| $\mathrm{Sp}_2$ | 2 | 1 | 1 | $1/2$ |
| $\mathrm{SO}_2$ with quadratic action | 2 | 1 | 2 | $1/4$ |
