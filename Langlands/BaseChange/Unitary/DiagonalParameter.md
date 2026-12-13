# Free parameters of a reversed diagonal

For commutative groups $G,H$, let $c$ be an involutive endomorphism of $G$ and let $s:H\to G$ embed the scalar group into its fixed points. Suppose each norm $x c(x)$ belongs to the scalar image. The diagonal similitude equation on $n$ entries is $x_i c(x_{i^*})=s(a)$, where $i^*$ reverses the order on `Fin n`.

`project` keeps the entries indexed by `First n`, the indices with $i\le i^*$, together with a multiplier indexed by `Extra n`. The latter type has one element if reversal has no fixed point and is empty otherwise. `injective` proves uniqueness on solutions. When there is a middle index its norm determines the multiplier by injectivity of $s$. In all cases cancellation recovers the remaining entries.

`lift` proves existence for arbitrary retained coordinates. It chooses the multiplier by the middle norm or the free parameter and puts $s(a)/c(x_{i^*})$ in each later position. Involutivity and the fixed scalar identity give the equation at the corresponding earlier position. This argument also covers the empty diagonal.
