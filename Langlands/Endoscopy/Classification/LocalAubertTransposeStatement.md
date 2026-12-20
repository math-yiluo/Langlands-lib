# Virtual transfer from finite combinations of matching tests

`LocalAubertTransposeStatement` isolates a finite linearity argument for the two uses of transfer in AGIKMS, Theorem 5.4.1. It takes an Aubert family, a proposed twisted virtual value, closure of the two ordered factors and the character identities at the original tempered parameter. It asserts the following two implications independently.

* `PrincipalTranspose` implies `Principal`, the equality of the twisted virtual value and the normalized connected sum.
* `EndoscopicTranspose` implies `Endoscopic`, the equality of the supported virtual sum and the product of the two normalized factor sums.

The source parameters are tempered, and the table presentations identify temperateness with Arthur dimension one on every block. Thus the source distinguished Arthur elements vanish. The ambient and factor normalization indices belong to their own groups. The matching conditions on individual traces are defined in `LocalAubertTranspose`. The statement leaves their existence and the twisted sign comparison open.
