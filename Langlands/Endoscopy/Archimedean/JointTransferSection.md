# A linear section on the joint transfer image

The reverse compact type bound in Mœglin–Waldspurger, vol. 1, IV.3.4–5,
pp. 461–464, concerns tuples coming from **one** source test. Here the range
of the product map enforces that restriction. A type bound on a target
class means that some representative has the indicated left and right types.

`LinearLifts` asks for a single complex-linear right inverse on that range.
For any tuple of finite target bounds there must be a finite source bound
for the values of this same inverse on all classes satisfying those bounds.
No topology on the range or continuity of the section is asserted.

`JointTransferSectionStatement` is an algebraic strengthening of the reverse
bound under two hypotheses on the simultaneous spectral projectors. Each
cut must preserve equality of joint transfers. For each tuple of target
bounds one finite cut must fix the transfers of all tests satisfying those
image bounds. These are the descent and support properties motivated by
`ImaginaryCompactTransferStatement`. The strengthening comes from lifting
single spectral labels linearly and extending summation from finitely
supported families. It does not assert that arbitrary tuples are transferable.
