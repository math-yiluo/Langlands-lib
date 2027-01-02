# Products of the two parallel reflections

`IsShift g v` says that an affine Weyl element acts by translation by $v$.
It is compatible with products, inverses and powers. For a simple root $a_i$,
write $s_i$ and $r_i$ for the reflections at levels zero and one in the
coordinates of `Sector`. The reflection formula shows that $r_i s_i$ is the
translation by the simple coroot $a_i^\vee$. Thus multiplying these elements
along the list from `Sector` gives an element $t$ translating by the regular
vector $v$. Its nonnegative powers are distinct by evaluation at a simple root.

Set $b_i=t(r_i s_i)^{-1}$ and $w_i=t s_i$. The displacement
$\delta_i=v-a_i^\vee$ of $b_i$ lies in the kernel of $a_i$, so $s_i$ commutes
with $b_i$. Consequently $r_i b_i=b_i r_i=w_i$, giving
$w_i^2=b_i^2$ and $r_i w_i^2=b_i w_i$. These are the group identities used
when multiplying the galleries for $w_i$ and $w_i$.
