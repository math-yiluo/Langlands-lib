# Extending a twisted centre by the endoscopic group

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.7, pp. 10–11, construct the endoscopic twisted space as a
contracted product. `CentralProductStatement` isolates the construction
on geometric points. In its intended application $Z$ is the group of
coinvariants of the source centre, $E$ the twisted centre, $H$ the
endoscopic group on geometric points, and $ξ$ the homomorphism to the
centre of $H$. Only the left torsor action of `B` is needed.

`Space` is the quotient of $H × E$ by the identifications
$$[h ξ(z), e]=[h,z e].$$
The statement gives the exact criterion `Balance` for equality of pairs
and a bijection $g \mapsto [g,e]$ for **each** origin $e$. Accordingly,
left and right multiplication on the first coordinate give a `TwistedSpace`
whose adjoint action at $[g,e]$ is conjugation by $g$. This realizes
inner twisting.

Suppose a group $Γ$ acts by automorphisms $ρ$ on $H$ and permutations
$A$ on $E$. `Compatible` requires that each translation $z$ transform
under $σ$ by some common $w$ both in $H$ and on $E$. This suffices for
the diagonal action to descend and respect the two group actions.
In the chart with origin $e$, write $A_σ e=z_σ e$. The fixed-point
criterion is then $ρ_σ(g) ξ(z_σ)=g$ for every $σ$. It follows by moving
the central factor back to the first coordinate. The statement gives
no existence assertion for a fixed point, in accord with I.1.7(2).

The construction takes the central homomorphism and compatible actions
as inputs. Its scope is the abstract quotient with action on points,
without a representability or continuity assertion.
