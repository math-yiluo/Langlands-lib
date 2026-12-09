# Smooth Cartesian germs

`SmoothCartesianGerm x` is the complex algebra of germs at a point \(x\) of a real normed space \(E\) with representatives smooth at \(x\). The algebra operations come from pointwise operations on functions. A representative with a nonzero value at \(x\) has a smooth reciprocal near \(x\).

For \(v \in E\), `directional` sends the germ of \(f\) to the germ of \(y \mapsto df_y(v)\). Eventual equality of functions gives eventual equality of their Fréchet derivatives. The Fréchet product rule makes `directional` a complex derivation, and symmetry of the second Fréchet derivative gives commutation for every pair of constant directions.

`complexDirectional` extends these derivations to \(\mathbb C \otimes_{\mathbb R} E\). Its value on \(c \otimes v\) is \(c\) times the real directional derivative in \(v\). Tensor induction and complex linearity of the operators give commutation for every pair of complexified directions.
