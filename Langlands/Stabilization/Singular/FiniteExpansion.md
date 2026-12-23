# Finite-place expansion of the kernel of (6.5.1)

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.6,
pp. 382–384, describes the kernel of (6.5.1) by duality in (6.6.1) and
reduces its generation to finite places. This statement uses the relative
character module $R$ of the reference centralizer map $H\to J$ to express
that conclusion. Put $D=\operatorname{Hom}(R,\mathbb C^\times)$.

At a place $v$, `LocalCharacters` consists of the complex characters of
$\pi_0(D^{\Gamma_v})$. The condition `InLocalKernel` asks for triviality on
the image of $Z(\widehat H)^{\Gamma_v}$. The function `localValue` first
regards a globally fixed point as locally fixed and then evaluates the
character on its component.

`FiniteExpansionStatement` applies to any identification $e$ of components
as in the type of (6.5.1). For a character $o$ of the derived centralizer's
fixed dual components, its projection is trivial exactly when the pullback
of $o$ via $e$ and the component map is a product of `localValue` functions
for a finite set of finite places, each from a character in the local kernel.
The empty set gives the trivial character. The statement holds for any such
isomorphism since both sides use the same identification.
