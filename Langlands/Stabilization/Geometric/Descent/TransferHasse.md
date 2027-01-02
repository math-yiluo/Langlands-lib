# Reductive Hasse pairings on a torus quotient

Arthur, *A stable trace formula II. Global descent formulas*, §5, pp. 66–71, reduces the comparison of two pairings to tori. The intermediate group can have a non-simply connected derived group. This module gives the two changes of group used in the reduction. The pairings themselves enter as arithmetic hypotheses. For their origin see Kottwitz, *Stable trace formula. Cuspidal tempered terms*, §§3.4–4.4, especially (3.4.5.1) and (4.2.4).

For a number field $F$, `HasseFamily F` gives a pointed bijection for every connected reductive $H/F$ from the Hasse kernel of $H$ to the complex characters of the finite locally trivial part of $H^1(F,Z(\widehat H))$. The neutral class gives the constant character one. The bijections respect maps to tori and projections of $z$-extensions. There is one further condition for exact sequences of tori. The positive connecting maps must be adjoint as in `TorusSequence.Adjoint`. The adelic equivalence `tate` used there comes from `globalTorusTateNakayama` and has the evaluation specified in `tate_spec`. This is a joint hypothesis in the stated generality, including groups with factors of type $E_8$. The cited passages motivate the conditions and are not asserted to supply that generality. `HasseFamily.data` specializes the family to the three pairings in `Parameter.HasseData` for a map $I\to G$ and a torus quotient of $G$ by its simply connected derived group.

A `HasseCover I` consists of a $z$-extension $H\to I$ and a presentation of its cocenter $D=H/H_{\rm der}$. For connected reductive $I$, `nonempty` applies existence of a factored $z$-extension and of the cocenter quotient. `surjective` uses the factorization of the induced kernel and the Hasse lifting theorem for the projection. `bijective` applies the cocenter comparison on dual classes and its restriction to locally trivial classes. Consequently one can lift a Hasse class $x$ of $I$ to $H$ and project it to $D$. One can also pull a dual class $a$ back to $H$ and take its unique preimage on $D$. `pairing` applies the two naturality laws and the two lift equations to obtain

$$
 \langle \operatorname{project}(x),\operatorname{dual}(a)\rangle_D
 = \langle x,a\rangle_I .
$$

Only the choice of the lift on the group side uses surjectivity alone. The evaluation identity is independent of this choice.
