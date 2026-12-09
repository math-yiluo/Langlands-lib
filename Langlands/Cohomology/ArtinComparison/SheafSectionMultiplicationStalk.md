# Multiplication by a section on a stalk

For a ringed space \(X\) and sheaves of \(\mathcal O_X\)-modules \(F\) and \(L\), the morphism `sheafSectionMultiplication` sends \(F\) to \(F\otimes L\) by tensoring with a section \(s\colon\mathcal O_X\to L\). Given an \(\mathcal O_{X,x}\)-linear isomorphism \(e\colon L_x\cong\mathcal O_{X,x}\), `sheafSectionStalkScalar` is the image under \(e\) of the germ \(s_x(1)\).

`SheafSectionMultiplicationStalkStatement` identifies the resulting map on stalks with multiplication by this scalar, using isomorphisms of its source and target with \(F_x\). The source isomorphism uses the inverse right unitor followed by the stalk tensor comparison and the unit stalk isomorphism. The target isomorphism uses the stalk tensor comparison and \(e\). Naturality of the stalk tensor comparison reduces the equality to its value on simple tensors, where it follows from the linearity of \(s_x\).

This gives the local scalar form of multiplication by the hyperplane equation in the proof of Lemma 8. [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
