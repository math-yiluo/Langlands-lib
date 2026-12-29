# A local finiteness test for the global indices of the proper expansion

Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.1)–(6.2), regroups a sum over proper endoscopic data using global stable semisimple classes. `ProperRow.regroup_identity` uses finiteness of the set of occurring global indices. This module reduces that finiteness to a local geometric condition and a lifting problem.

For a component and a set of rational points, `BoundedCover` supplies a z-extension, a finite set of places containing the infinite ones, hyperspecial levels outside that set, and semisimple lifts of the points bounded there. The common finite set in this condition may depend on the component and the set of points.

`localClass` takes the geometric conjugacy class at a specified place. Given a bounded cover and a finite local image, `finite_stable_image` chooses one representative for each global geometric class. Equality of the local geometric classes forces equality of the global geometric classes by `geometric_conjugacy_of_local`. This embeds the set of global geometric classes into a finite set. `CentralQuotient.finite_stableClasses` now bounds the number of global stable classes.

For a family of proper row models, `point` retains the datum, base component and global representative of each lift with nonzero indicator. `sections` takes all such points for a specified datum and component. `sections_spec` shows they are semisimple, elliptic and bounded away from the original set of places. The definition allows rows with vanishing total coefficient.

`finite_key` assumes a bounded cover and a finite local geometric image at one place for each such set of sections. It takes the finite union of the tagged stable images over the finite datum and component sets. Each global index belongs to this union by the representative identity in `globalClass_spec`. The hypotheses still require geometric control at the chosen places and construction of the bounded lifts.
