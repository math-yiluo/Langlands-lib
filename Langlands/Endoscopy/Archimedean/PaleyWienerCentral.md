# Splitting the central restriction on Paley–Wiener families

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.6, pp. 438–439, reduces the general character to a character on a central extension. On p. 439 the parameter space upstairs has an extra summand from the fixed split center of the kernel. `PW.PaleyWienerCentralStatement` isolates the analytic operation on families, with the estimates and inductive limit topology of IV.1.3.

`CentralSplit P Q c` specifies an injection of the downstairs indices into the upstairs indices. At each index in the image it gives orthogonal complex linear coordinates $(x,z)$ that respect real parts, where $z$ belongs to the extra space of dimension $c$. The two values of one plus the index size must be comparable with a common factor $K\ge 1$ in both directions. `CentralProfile c` supplies an entire function $\varphi$ of exponential type $s>0$ in the extra variables, satisfying every polynomial decay estimate of that type and $\varphi(0)=1$.

Restriction reads an upstairs function at $(x,0)$. Its right inverse sends $f_i$ to $(x,z)\mapsto\varphi(z)f_i(x)$ and gives zero off the image of the injection. Both maps are continuous and complex linear for the locally convex inductive limit topologies. Restriction preserves every radius $r>0$. Extension maps the radius $r$ stage into the radius $r+s$ stage, since both real projections are contractions and the polynomial factor upstairs is bounded in each degree by a constant times the product of the two polynomial factors.

The statement takes the normalized profile and coordinate data as inputs. It concerns families before taking Weyl invariants and makes no assertion about the construction of the group extension or the comparison of traces.
