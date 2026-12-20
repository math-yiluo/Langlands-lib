# Restricting the two arithmetic actions

`Langlands.Ngo.Local.cameralArithmetic` proves
[`CameralArithmeticStatement`](CameralArithmetic.md). It explains how
the arithmetic comparison of Ngô, §8.2.4, acts on the field determined
by the cameral monodromy of §§3.7.3 and 3.9.

Fix \(\gamma\in\Gamma\) and \(i'\in I\). By normality we can pull
\(\gamma^{-1}i'\gamma\) back to an element \(i\) of inertia. Apply
the two ambient actions to this identity. On the separable closure
we get \(\sigma_\gamma i=i'\sigma_\gamma\), and on the root datum
\[
 \pi(i)=A(\gamma)^{-1}\pi(i')A(\gamma).
\]
In particular, if \(i'\) lies in the kernel of \(\pi\), so does \(i\).
For \(z\) in the fixed field of this kernel we therefore have
\(i'\sigma_\gamma z=\sigma_\gamma i z=\sigma_\gamma z\).

Restrict \(\sigma_\gamma\) to the fixed field, using the restriction
for \(\gamma^{-1}\) as inverse. All ring and group laws can be checked
after inclusion in the separable closure. The same inclusion verifies
compatibility with the coefficient action, the formula for the action
of inertia and the field commutation identity.

The coweight maps compose in reverse order, so taking the coweight map
of the inverse automorphism defines a left representation. Its orbits
factor through the datum action, giving the local constancy assertion.
Taking weight maps in the conjugation identity gives the required
character relation. The root datum pairing gives adjointness, and
the weight map is invertible and carries every root to a root. Finally
the field inclusion and the cocharacter formula determine the two
actions pointwise, giving uniqueness.
