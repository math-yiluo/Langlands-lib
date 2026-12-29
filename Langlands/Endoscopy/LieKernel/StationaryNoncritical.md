# Cancellation and the orbital sum

For $v=j(p)$ take $\delta v=[y,v]$ and $\ell(v)=B(v,y)$. The change of variable given by right translation by $e(t)$ preserves the quotient measure, and changes $v$ to $e(t)^{-1}\cdot v$. Its first-order phase increment is
$$
B([v,t],y)=B(t,[y,v]).
$$
The operator norms of the adjoint map, the pairing as a map to the continuous dual, and $\ell$ give the uniform bounds required by `cancel_ball`. The first-order remainder estimate comes from `StationaryChart`. Hence for each sufficiently small positive $d$ there is a constant $C>0$ giving cancellation over the inverse image under $j$ of the closed ball of radius $d\|\delta v\|$ centered at $v$ whenever $C\|v\|<|a|\|\delta v\|^2$. The amplitude can be any function of the norm.

`orbital_sum` combines this cancellation with `orbit_separation` and the local evaluation `critical` at each intersection point. The finite patch argument from `StationarySum` gives a fixed ball and a fixed frequency threshold. Above that threshold the integral with any radial amplitude equal to one on the ball, provided the integrand is integrable, equals the sum of the critical contributions. The intersection may be empty.
