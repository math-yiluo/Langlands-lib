# Obtaining a loop on a faithfully flat coefficient cover

`Langlands.GroupScheme.Loop.localRepresentative` proves
`LocalRepresentativeStatement`, an auxiliary result for the quotient
description of the affine Grassmannian in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.1, p. 39. Let \(G\) be an affine smooth group over
\(k[[t]]\) and \(A\) a commutative \(k\)-algebra. Every framed class over
\(A\) becomes the class of a loop \(g \in G(B((t)))\) after a single
faithfully flat extension \(A \to B\).

## Proof

The class is represented by a framed torsor: an fppf torsor \(P\) under
\(G_{A[[t]]}\) on the disc \(\operatorname{Spec} A[[t]]\) together with a
section on the punctured disc.

1. *A faithfully flat cover from the closed fibre.* The base change
   `discGroup G A` of the affine group is affine, so the structure map of
   \(P\) is affine by `FppfTorsor.affine`. Let
   \(P_0 = P \times_{\operatorname{Spec} A[[t]]} \operatorname{Spec} A\)
   be its fibre along the origin \(t = 0\), the map given by the constant
   coefficient \(A[[t]] \to A\). The scheme \(P_0\) is affine, and its
   projection to \(\operatorname{Spec} A\) is flat and surjective, being a
   base change of the structure map of \(P\). Let \(B = \Gamma(P_0)\). The
   private lemma `affine_cover` composes the isomorphism
   \(\operatorname{Spec} B \cong P_0\) with this projection. The resulting
   map of affine schemes is \(\operatorname{Spec}\) of a ring map
   \(f\colon A \to B\), which is flat and surjective on spectra, hence
   faithfully flat (`flat_and_surjective_SpecMap_iff`). This gives a point
   \(u\colon \operatorname{Spec} B \to P_0\) over \(f\).

2. *A point on the closed fibre over \(B\).* Evaluation at the origin
   commutes with the coefficient maps \(A[[t]] \to B[[t]]\) (private lemma
   `origin_natural`). Hence the first projection of \(u\) and the origin of
   the \(B\)-disc define a point \(v\) of the pulled-back torsor
   \(P_B\) = `(x.map f).P` on the zero section of \(\operatorname{Spec}
   B[[t]]\).

3. *Lifting over the complete disc.* \(P_B\) is affine over the affine
   scheme \(\operatorname{Spec} B[[t]]\), hence an affine scheme. It is
   smooth by `IntegralTorsorPoint.smooth_of_isIso_leftSMul`: the shear
   isomorphism identifies the second projection \(P_B \times P_B \to P_B\)
   with the base change to \(P_B\) of the smooth group, and smoothness
   descends along the flat, surjective, quasi-compact map
   \(P_B \to \operatorname{Spec} B[[t]]\). The private
   lemma `lift_origin` composes \(v\) with
   \(\operatorname{Spec}(B[[t]]/(t)) \to \operatorname{Spec} B\), the map
   given by constants, to obtain a \(B[[t]]/(t)\)-valued point of \(P_B\).
   Since \(B[[t]]\) is \((t)\)-adically complete,
   `nonempty_ringPoint_of_quotient` lifts it to a section of \(P_B\) over
   the whole disc.

4. *Comparison with a coset.* The theorem `cosetImage` proves
   `CosetImageStatement`, whose flatness and local finite presentation
   hypotheses on \(G\) follow from smoothness. By its second part, a framed
   class over \(B\) whose torsor has a section over the disc lies in the
   image of `ofCoset G B`. Choosing a
   loop representing that coset gives \(g\) with
   `mapGrassmannian G f x = Quotient.mk _ (ofLoop G g)`.

The private lemma `disc_torsor_affine` records the affineness of the torsor
structure map used in steps 1 and 3.
