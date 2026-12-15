# Tempered specialization of the Arthur formula

`Langlands.Endoscopy.Parameter.TemperedSpecializationStatement k W N ν` concerns either place type, any topological group `W`, any natural dimension `N` and a positive continuous norm character `ν`. It combines two assertions at the level of representatives.

* For an A-representative with trivial Arthur action, `associatedHom ν` equals restriction at Arthur coordinate one. The restriction satisfies the L-conditions and has bounded Weil image.
* For an L-representative with bounded Weil image, ignoring the Arthur coordinate gives an A-representative with trivial Arthur action. Applying the associated formula recovers the original homomorphism.

The source for the formula and the last-factor convention is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.5 pp. 19–20, PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. Here the tempered convention on p. 20 is applied to the underlying GL homomorphism, without classical-group conditions. The assertions follow mathematically by factoring $(x,a)=(x,1)(1,a)$, specializing or adjoining polynomial variables, and observing that restriction and inflation leave the Weil action unchanged. The Deligne factor, when present, is unrestricted apart from the representation conditions. This file states these consequences without proving them.
