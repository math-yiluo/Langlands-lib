# The bounded pair for a change of gauge

`BoundedGaugeChange` works out the negative differential for the transition of torus covers in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.8, Proposition 2.8.1. It uses the cochain convention of `Cover.Torus`.

Suppose the finite Tits system is coherent, and write $t_p,t_r$ for its inflated cocycles. For a transition from $p$ to $r$, pull $s_{r/p}$ back to the Weil group by restriction of the absolute projection to the finite Galois extension. Lift its values through `restrictDualEquiv`. This is continuous and has finite image, hence is bounded.

The gauge differential identity gives the factor $t_p/t_r$ on expressing the cochain at a product in terms of its two values. Each cocycle has square one by `inflated_cocycle_sq`, so this factor also equals $t_r/t_p$. The calculation takes place after restriction, which detects equality and commutes with the Galois action. Thus `exists_boundedGaugeChange` obtains a pair with precisely the required negative differential. When the change cochain has square one, both coordinates of this bounded pair have square one.
