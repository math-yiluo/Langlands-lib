# Torus words in the rank-one Steinberg group

This module constructs the surjective symbol map used in the proof of
`Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelStatement`.
It applies to rank-one presentation data with exactly two opposite roots
over an arbitrary field.

The rank-one conjugation relation rewrites the negative Weyl word of
parameter \(a\) as the positive Weyl word of parameter \(-a^{-1}\).
Conjugation by the positive Weyl word of parameter one inverts the
parameter of a positive torus word. The opposite-root torus word
of parameter \(a\) is the inverse of the given root's torus word at \(a\).

For a chosen root, write \(c(a,b)=h(a)h(b)h(ab)^{-1}\).
The torus defects belong to the central kernel of the projection imposing
torus multiplicativity. Associativity gives (S1). The torus word of
parameter one is the identity, and conjugation by the Weyl word of parameter
one gives simultaneous inversion, proving (S2). The identity
\(c(a,-a^{-1})=1\) and (S1) give the cyclic rule
\(c(a,b)=c(b,-(ab)^{-1})=c(-(ab)^{-1},a)\).

For \(d=uv-1\ne 0\), set \(t=d/v\) and \(s=d/u\). Two rank-one Bruhat
decompositions of \(w(1)^{-1}x(u)w(1)x(v)w(1)^{-1}\) have equal outer root
parameters. Cancelling the outer factors identifies the torus products
\(h(t^{-1})h(v^{-1})=h(u^{-1})h(s^{-1})\). Inversion and the cyclic
rule give \(c(-d^{-1},u)=c(-d^{-1},t)\). Taking
\(d=-a^{-1}\), \(u=(1-a)b\), and \(v=d/b\) yields the Steinberg relation
\(c(a,b)=c(a,(1-a)b)\) for \(a\ne1\).

`rankOneTorusKernelMap` evaluates the symbols of `SymplecticSteinbergK2`
in these defects. The opposite root gives the inverse of \(c(b,a)\).
The range in the Steinberg group is central and contains the defects for
both roots, so it contains their normal closure, which is the entire kernel.

These identities specialize H. Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés* (1969), Lemma 5.2(g)–(h),
printed p. 24 (PDF p. 25), and Proposition 5.5, printed pp. 26–28
(PDF pp. 27–29). The two decompositions implement the comparison of
the middle Bruhat factors on printed p. 27. The formula for the
opposite defect is Lemma 5.4(a), printed p. 26 (PDF p. 27).
Source ID `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
