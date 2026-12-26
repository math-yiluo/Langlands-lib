# Conjugacy classes met by a unipotent radical translate

This is a derived step toward rational support for ordinary induction in Arthur, *A stable trace formula I*, §2, pp. 30–34. It concerns the radical integral before taking the remaining averages in the constant term.

Take a rational Levi embedding of global K-groups over a number field, a finite set of places containing the archimedean ones, a central torus and a rational unipotent element $x$ of one Levi component. Choose a rational parabolic with that Levi and its geometric unipotent radical $U$. Write $Y(z)$ for the localized image of $x$ multiplied by the image of $z$ from the product of the $U(F_v)$ over the given places.

`UnipotentRadicalCellsStatement` asserts that every $Y(z)$ belongs to the target height subgroup $H$ and is unipotent at each place. Given finite lists covering the local unipotent classes by conjugacy, and any sigma-finite left invariant Borel measure on the product of radical groups, there is a finite set of elements of $H$ whose $H$-conjugacy classes contain $Y(z)$ for almost all $z$. Each selected class has `HasOpenRadicalIntersection` with the given Levi element. This means that for some compatible parabolic a nonempty open set of radical parameters gives points of that class. Conjugation here does not include translations by the central torus.
