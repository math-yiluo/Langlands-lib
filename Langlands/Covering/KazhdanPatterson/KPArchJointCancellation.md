# Cancellation on repeated-eigenvalue triangular lines

`signedJointSource` expresses the fully averaged signed kernel in the product of the infinite completion groups. This is a joint spherical test by `fullAverage_spherical`.

At the selected place, `HasZeroShearIntegral.triangle` takes shear cancellation on all complementary fibers to vanishing of every triangular integral with equal diagonal entries $a,a$. Here $a$ can be any nonzero element of the model field. On a bi-unitary slice the value at the triangle equals the value at
$$
 n(z)\,\|a\| I_2.
$$
Indeed, both have radius $\|a\|$ and normalized excess $\|z\|^2$, so `eq_profile` gives equality. The matrix coordinate map takes multiplication by an inserted matrix to multiplication in just its selected coordinate. The tuple having $\|a\| I_2$ in that coordinate and arbitrary remaining entries therefore contributes a complementary element fixed by $q$. The shear condition applies with precisely that element.

`jointTransfer_signed_cancel` uses the signed `placeMass` relation at the selected place. By `fullAverage_signed_shear` and the preceding argument, the ordinary triangular integral vanishes. `TriangleMatching.jointTransfer_triangle` then gives absolute convergence and integral zero on the lifted powered line, for arbitrary values in all other cover coordinates. The family of matching operators must agree at the selected place with the operator of the given `TriangleMatching`.
