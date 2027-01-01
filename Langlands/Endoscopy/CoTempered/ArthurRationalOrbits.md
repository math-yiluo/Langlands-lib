# Inversion dimensions at a rational parabolic cut

`ArthurRationalOrbitsStatement` supplies orbit tests for the regular
comparisons in the application of AGIKMS §6.2. It concerns the connected
reductive rational models of `RationalWeyl.CompactModel`. All levels use
the same additive Haar measure over the same nonarchimedean local field.
Each specified section satisfies `RationalLevel`.

Write $P_\chi,L_\chi,N_\chi$ for the dynamic parabolic, centralizer and
radical. Write $w\chi$ for conjugation by the chosen representative and
$-\chi$ for the opposite cocharacter. Let $\chi,\psi$ be a compatible
nested pair, with $\psi$ on the compact model's torus, and take a lift $w$
for $\chi$. The following subgroup identities and containments are on all
test schemes. The product coordinates and compact tests use rational points.

* For a lift $v$ on a moving group $H$ with cocharacter $\tau$, assume a
  monomorphic inclusion $j:H\to G$ identifying the second factor of a
  topological product for $L_\psi$ and matching compact levels on $N_\tau$.
  Assume $P_{-w\chi}\subset P_{-\psi}$,
  $L_\psi\cap N_\chi=j(N_\tau)$ and $j^{-1}(N_{-w\chi})=N_{-v\tau}$.
  Then $d(w)=d(v)$ and the product satisfies `LeviInsertion.Tests`.
* For an outer lift $a$ for $\psi$ in the same compact model, assume
  $w^{-1}=p a^{-1}$ with $p\in P_\chi$ and $a\psi=-\psi$. Suppose
  $-w\chi,\psi$ are a compatible nested pair and
  $L_\psi\cap N_\chi\subset N_{w\chi}$. Then $d(w)=d(a)$ and the inclusion
  $N_\psi\subset N_\chi$ gives `OrbitData` for the identity homomorphism.

Here $d$ is the tangent dimension of the inversion group. Equal dimensions
allow the comparison at arbitrary common Haar normalization. No choice of
unit mass for the ring of integers is required. The assertions leave the
existence of these block coordinates, cocharacters and regular sections
as hypotheses. They do not construct a disconnected full orthogonal tower.
