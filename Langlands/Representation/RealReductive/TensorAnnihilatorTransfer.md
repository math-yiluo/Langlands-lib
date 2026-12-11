# Enveloping annihilators under tensor products

For a complex Lie algebra module \(M\), `envelopingAnnihilator` is the kernel of its action of the universal enveloping algebra \(U\). If the annihilator of \(M\) is contained in the annihilator of \(V\), then `tensorLift_kill_of_envelopingAnnihilator_le` shows that any element killing \(M\otimes F\) also kills \(V\otimes F\).

Use the left regular action on \(U\). For \(m\in M\), evaluation \(a\mapsto am\) is a Lie algebra intertwiner. Its tensor with the identity on \(F\) intertwines the tensor Lie actions by the Leibniz rule, hence also the enveloping actions. Apply it to the result of acting by \(u\) on \(1\otimes f\) in \(U\otimes F\). If \(u\) kills \(M\otimes F\), every coefficient in a basis of \(F\) kills every \(m\). By the annihilator inclusion those coefficients also kill every \(v\in V\). Evaluation at \(v\) therefore gives \(u(v\otimes f)=0\), and pure tensors span \(V\otimes F\).
