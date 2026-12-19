# The simply connected central cover of a semisimple group scheme

Source:

- B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*
  I, Panoramas et Synthèses 42–43 (2014):
  - Definition 3.1.1, p. 81: a reductive \(S\)-group is a smooth
    \(S\)-affine group scheme whose geometric fibres are connected reductive
    groups; a semisimple \(S\)-group is a reductive \(S\)-group whose
    geometric fibres are semisimple;
  - Exercise 6.5.2, p. 235: a semisimple group over a non-empty scheme
    \(S\) is simply connected when its geometric fibres are simply
    connected. Part (i): for every semisimple \(S\)-group \(G\) there is a
    central isogeny \(\pi : \widetilde G \to G\) from a simply connected
    semisimple \(S\)-group, unique up to unique isomorphism carrying \(\pi\)
    to \(\pi'\).

Printed page numbers equal PDF page numbers in the cited file.

## Statement

`Langlands.GroupScheme.AffineSimplyConnectedCentralCoverStatement.{u}` is a
`Prop`-valued definition. It says: for every commutative ring `A : Type u`,
writing `S = Spec A`, and every group scheme `G` over `S` with

- `IsReductive G` (smooth, affine over `S`, connected reductive geometric
  fibres), and
- `∀ s : S, IsSemisimple (geometricFiber G s)` (semisimple geometric fibres),

there exist a group scheme `C` over `S` and a homomorphism `π : C ⟶ G` with

- `IsReductive C`,
- `IsFibrewiseSimplyConnected C`: every geometric fibre `geometricFiber C s`
  is simply connected (`IsSimplyConnected`, which includes semisimplicity),
- `IsCentralIsogeny π`: `π` is finite, flat, surjective and locally of finite
  presentation, with central scheme-theoretic kernel.

The two hypotheses on `G` together say that `G` is a semisimple
\(S\)-group in the sense of Conrad's Definition 3.1.1. The conclusion says
that `C` is a simply connected semisimple \(S\)-group in the sense of
Exercise 6.5.2 and `π` a central isogeny. The statement is the existence half
of Exercise 6.5.2(i), restricted to affine base schemes \(S = \operatorname{Spec} A\).
The uniqueness half is not part of it, and neither are non-affine bases.

This file states the result as a definition and does not prove it.

## Mathematical content

Conrad sets the exercise after the Isogeny and Existence Theorems for split
reductive group schemes (Theorem 6.1.16, p. 196) and the Isomorphism Theorem
(Theorem 6.1.17, p. 197). The expected proof goes as follows. Étale-locally on
\(S\), \(G\) is split. The simply connected root datum with the same root
system as \(G\) is the root datum of a split simply connected group (Existence
Theorem), and the Isogeny Theorem gives a central isogeny from it onto \(G\).
Uniqueness up to unique isomorphism lets these local covers descend along the
étale cover.

## Use

The module `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction`
uses this statement for a reductive model over the integers of a
nonarchimedean local field. Applied to the relative derived group of the
model, it gives a reductive model of the simply connected cover of the derived
group of the generic fibre.
