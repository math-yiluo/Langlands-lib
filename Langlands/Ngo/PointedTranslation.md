# Change of frame and lift

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §1.3.6, pp. 11–12, describes a pointed torsor by a homomorphism to a semidirect product. This module gives the action on the choices in [pointed monodromy](PointedMonodromy.md) and proves its change of base point formula.

For a [twisted Cartan space](ToralTwist.md) $A$ and a test scheme $T$, `A.Pointing T` consists of a frame $s$ of the right outer torsor and a point $x$ of the Cartan space. The point on the characteristic space is the image of $x$ under the quotient map. Write $w_s$ for a constant Weyl section in the frame $s$. For $q=(w,d)$ in the semidirect product of the split Weyl group with the outer group $D$, `W.translate` acts by
$$
 (s,x)\cdot(w,d) = (s d,(w^{-1})_s\cdot x).
$$
This preserves the quotient point by `point_cover` for the [twisted Weyl action](ToralTwistWeyl.md). To check `translate_mul`, apply $(v,b)$ next. In the original frame the second Weyl label is $d(v^{-1})$, giving the product $d(v^{-1})w^{-1}=(w d(v))^{-1}$. The frame becomes $s(db)$. The identity acts trivially and `restrict_translate` shows that the action commutes with restriction to another test scheme.

For a test scheme whose underlying space has just one point, a locally constant outer label is determined by its value there. Thus `EtaleRightTorsor.existsUnique_const` gives a unique element of $D$ relating any two frames. If there is a unique Weyl label relating the two lifts in the first frame, `existsUnique_translate` combines that label, inverted, with the outer element. This applies to any two choices over a geometric regular point by the simple transitivity clause of `PointedOrbitStatement`.

On geometric points `isPointedMonodromy_iff` combines the two equations for the frame and lift into $\sigma t=t\cdot\pi(\sigma)$. Because restriction commutes with translation,
$$
 \sigma(t\cdot q)=(t\cdot\pi(\sigma))\cdot q
    =(t\cdot q)\cdot(q^{-1}\pi(\sigma)q).
$$
This proves `isPointedMonodromy_translate` whenever the original translation equations hold. The calculation does not use the existence of lifts or the regularity of the quotient point.
