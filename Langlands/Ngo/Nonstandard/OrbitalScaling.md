# Rescaling the stabilizer Haar measure

The stable integral in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.7 and 1.12.7 uses a fixed measure on the ambient group and a transported measure on the stabilizer of each rational representative. This module derives the change in the integral from those conventions. It uses the [stable Lie integral](LiePicard.md) and [uniqueness under scaling of compatible quotient measures](../../Analysis/Local/QuotientCompatibleScaling.md).

Fix a reductive Lie orbit $d$ with commutative stabilizer $J$ and two Haar measures $dt,du$ on $J(F)$ satisfying $du=b\,dt$ for a nonnegative real $b$. In a given rational class, the two identifications with the stabilizer of its representative agree pointwise by their transporter formulas. Their pushforwards therefore differ by the factor $b$. The measure of the ambient group stays fixed. Compatibility with quotient integration then gives

$$ b\,d\dot g_{du}=d\dot g_{dt}.$$

`ReductiveLieOrbit.class_measure_smul` proves this class by class. `ReductiveLieOrbit.orbital_smul` moves the factor through the finite sum and into each quotient measure. This gives $b\,SO(1_{\mathfrak g(\mathcal O)},du)=SO(1_{\mathfrak g(\mathcal O)},dt)$, without any assumption on a presentation of the integral by point counts.
