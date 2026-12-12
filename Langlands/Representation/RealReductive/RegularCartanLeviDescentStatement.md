# Descent of regular elements to an elliptic Cartan of a Levi group

`Langlands.RealReductive.RegularCartanLeviDescentStatement R` concerns a real
reductive group of inner type. It asserts the following facts for a Lie subalgebra
$\mathfrak h$ with Cartan subgroup $H=Z_{{}^0G}(\mathfrak h)$.

* If $\mathfrak h$ is an elliptic Cartan subalgebra and $\gamma\in H$ is regular,
  then $Z_G(\gamma)\cap{}^0G$ is compact.
* If $\mathfrak h$ is a $\theta$-stable Cartan subalgebra, there is a cuspidal
  parabolic with split Lie algebra $\mathfrak h\cap\mathfrak p$ such that every
  regular $\gamma\in H$ has the form $t\exp Y$. Here $Y$ lies in the split
  Lie algebra with $\exp Y\in{}^0G$. The element $t$ belongs to the Cartan subgroup
  in ${}^0L$ attached to the same Lie algebra in the full Levi $L$, and it is
  elliptic regular for $L$. In particular the centralizer of $t$ in ${}^0L$ is compact.

## Origin

This formulation isolates the group-theoretic descent in N. R. Wallach,
*Real Reductive Groups I* (1988), §7.4.1, printed pp. 243–244, using the
regular-element structure of §2.4.4, printed pp. 63–64. In the Library the
full Levi is a real reductive group with its own zero group. Consequently the
ellipticity condition on the Levi element uses the intersection of its centralizer
with this zero group. The split parameter in `splitPartSlice` incorporates the
ambient zero-group condition on the exponential.
