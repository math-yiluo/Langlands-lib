# Lift of the complex polar Iwasawa chart

The rank-two chart is inserted into two matrix coordinates at one complex
place. The permutation sign multiplies the polar unitary chart on the
left. This signed chart is continuous on the parameter plane and smooth
in the strip \(-1<t<1\).

Suppose the noncompact chart and its positive diagonal and upper
transvection factors have continuous lifts through a covering
homomorphism. The product obtained by removing the two triangular
factors projects to the signed polar chart when \(r>0\) and
\(t=(1+r^2)^{-1/2}\), by `wn_eq_iwasawa` and `chartCompact_polar`.
The polar parameter plane is contractible. Lift its signed chart from
the value of that product at \((r,\theta)=(1,0)\). Uniqueness of lifts on
the connected positive radial half-plane proves the lifted factorization
for every \(r>0\) and every real \(\theta\).

`IsArchimedeanSmooth.contDiffOn_comp_archimedeanLift` and the smoothness of
right translation give smoothness in the strip for the value of a smooth
section on the lifted chart with fixed left and right translates.
