# Spanning on the closure of a carrying set

`MeasuredSpanningLaws` is a derived sufficient criterion for the linear extension in Mœglin–Waldspurger, volume 1, II.1.5, p. 196. The input consists of `PointMeasures` for a converging point family. The ordinary generators use the chosen neutral centralizer measures.

Assume the character is unitary and the closure of every rational twisted conjugacy class is contained in a finite union of rational classes. A distribution carried by $O$ in the sense of `Carried` belongs to

$$ \operatorname{span}_{\mathbb C}\{e_p:p\in\overline O\}. $$

Here $O$ need only be contained in finitely many classes. The points in the conclusion may belong to boundary orbits. A separate implication gives the closure hypothesis from any continuous invariant in a $T_1$ space whose fibers are contained in finite unions of rational classes.

When the charts at conjugate points admit `PerturbationTransport.Alignment` in each row, the generation result and preservation of finite relations give `PointMeasures.Presentation`. The statement makes the orbit finiteness, character and chart hypotheses explicit. It does not construct an invariant parameter or supply convergence of the perturbed integrals.
