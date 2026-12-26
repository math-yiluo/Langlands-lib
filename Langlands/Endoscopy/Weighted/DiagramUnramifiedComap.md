# Unramified integral points along a model homomorphism with the valuative property

Let \(F\) be a nonarchimedean local field, \(F^{\rm nr}\) its maximal unramified extension
(`inertiaFixedField F`) with valuation ring \(O\) (`fixedFieldIntegers F`), and \(\bar F\) the
separable closure. This module compares the unramified integral points (`unramifiedUnit`) of
two integral models along a model homomorphism whose underlying morphism of schemes satisfies
the existence part of the valuative criterion, for instance a universally closed one.

## Lifting along the valuative criterion

`exists_unramifiedIntegerPoint_lift`: let \(\psi:X\to Y\) be a homomorphism of group schemes over
\(\mathcal O_F\) with `ValuativeCriterion.Existence` for its morphism of schemes. If
\(z\in X(F^{\rm nr})\) has image \(\psi(z)\) coming from a point \(c\in Y(O)\), then \(z\) comes
from a point \(y\in X(O)\).

*Proof.* The underlying morphisms of \(z\) and \(c\) form a commutative square
\(\operatorname{Spec}F^{\rm nr}\to X\), \(\operatorname{Spec}O\to Y\) over \(\psi\), that is a
`ValuativeCommSq` for the valuation ring \(O\) with fraction field \(F^{\rm nr}\). The existence
part of the valuative criterion gives a lift \(l:\operatorname{Spec}O\to X\); it lies over
\(\operatorname{Spec}\mathcal O_F\) because \(c\) does, and restricts to \(z\).

## The comparison

`unramifiedUnit_eq_comap_inf_of_existence`: let \(\varphi:L\to M\) be a homomorphism of integral
models over \(\mathcal O_F\) extending \(f:C\to H\), with the existence part of the valuative
criterion. Then
\[
 L(O) = f^{-1}\big(M(O)\big)\cap C(F^{\rm nr})
\]
inside \(C(\bar F)\), where \(C(F^{\rm nr})\) is the range of `C.affinePointMap` along the
inclusion \(F^{\rm nr}\subset\bar F\).

*Proof.* Membership in `unramifiedUnit` is tested by `mem_unramifiedUnit_iff` through the
generic point equivalences, which are natural for \(\varphi\)
(`genericPointMulEquiv_naturality`) and for the inclusion \(F^{\rm nr}\subset\bar F\)
(`genericPointMulEquiv_affinePointMap`). The map \(O\to\bar F\) used by `unramifiedUnit` is
\(O\to F^{\rm nr}\subset\bar F\). The inclusion from left to right is immediate. Conversely, a
point of \(C(F^{\rm nr})\) whose image comes from \(M(O)\) has, after the injective extension of
scalars to \(\bar F\) (`TwistedFixed.affineMap_injective`), image in \(M(F^{\rm nr})\) coming
from \(M(O)\); `exists_unramifiedIntegerPoint_lift` lifts it to \(L(O)\).
