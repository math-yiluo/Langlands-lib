# Selecting a nonstandard Levi pair by common directions

`DiagramLeviTransferStatement` formulates the step from the diagram on the maximal tori to the corresponding Levis in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3 and 6.3, pp. 151, 161–162, 170 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). It uses the integral root table in `DiagramRootScale` and the convention for the rational isogeny in `DiagramIsogeny`.

Let $T$ be the maps of that diagram. The two simply connected groups have based data $A,B$. Their coroots are placed by $e_1,e_2$ in the lattices $Y_E,Y_F$ of the two larger tori. For each real homomorphism $r:Y_E\to\mathbb R$ and each matched pair of coroots the first conclusion is
$$
 r(e_1(\alpha^\vee))=0\quad\Longleftrightarrow\quad r(\pi f e_2(\beta^\vee))=0.
$$
Indeed the second argument of $r$ equals the first multiplied by the positive integer of the root table. `firstLevi` and `secondLevi` impose these tests for all $r$ in a common subspace $R$.

`DiagramLeviData` requires the semisimple spanning conditions of `DiagramIsogeny`, compatible finite group actions on the table, a Levi description of the first subset and a choice of simple roots with this subset given by a chamber face. Then the matching sends the first subset onto the second. `DiagramLeviTransfer` supplies a rational nonstandard isogeny with the prescribed projection formula, a common action inducing the two given actions and a `LeviPair` with exactly those subsets. The second Levi property is part of the conclusion. It is obtained by transporting a defining cocharacter through the rational isogeny and clearing denominators. The final field `standard` records the simple coroot conditions of `StandardCorootPair` for this pair.
