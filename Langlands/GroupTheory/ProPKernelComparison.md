# Normal pro-`p` subgroups and kernels of maps onto finite groups

Module `Langlands.GroupTheory.ProPKernelComparison` (namespace `Langlands.Cohomology`).

Let `G` be a topological group and `p` a natural number.

- `continuous_of_isOpen_ker`: a homomorphism from `G` to a discrete group is continuous when
  its kernel is open.
- `IsProPSubgroup.le_ker_of_normal`: let `H` be a normal pro-`p` subgroup of `G` and
  `f : G → Q` a surjective homomorphism with open kernel onto a group `Q` in which every normal
  `p`-subgroup is trivial. Then `H ≤ ker f`. Indeed `f` is continuous for the discrete
  topology on `Q`, so `f(H)` is a `p`-group (`IsProPSubgroup.isPGroup_map`); it is normal
  since `f` is surjective, hence trivial.
- `IsProPSubgroup.ker_eq_ker`: two surjective homomorphisms `f : G → Q`, `f' : G → Q'` with
  open pro-`p` kernels, onto groups without nontrivial normal `p`-subgroups, have the same
  kernel: apply the previous lemma in both directions.
- `eq_bot_of_isPGroup_units_pi`: in a product `∏_ι kˣ` of copies of the unit group of a field
  of characteristic `p` (`p` prime), every `p`-subgroup is trivial, since `x ^ (p ^ r) = 1`
  forces `x = 1` in characteristic `p` (`ExpChar.pow_prime_pow_mul_eq_one_iff`).

These lemmas identify the kernel of a reduction map with a given pro-`p` subgroup without
comparing the integral models that define the two maps: for instance, the kernel of reduction
on a parahoric subgroup of a `p`-adic group onto the rational points of a connected reductive
group over the residue field.
