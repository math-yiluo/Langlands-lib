# Aligning chambers by the relative Weyl group

`apartmentAlignment` proves `ApartmentAlignmentStatement`. Existence follows
from `FixedSubtorusReflection.exists_twist_fixed_generic`.

For uniqueness on a chamber, suppose $a,b$ are the torus actions of the
corrections by $g,h$ of the same automorphism. Then $hg^{-1}$ normalizes the
torus and acts by $ba^{-1}$. Suppose the images $aν,bν$ of a generic
cocharacter have identical positive roots. Acting on a character by this
normalizer class and pairing with $bν$ gives its original pairing with $aν$.
Thus the class stabilizes the positive roots of the generic cocharacter $bν$.
By `hasTrivialPositiveRootStabilizer` it is trivial. The normalizer point
therefore centralizes the torus, which gives $a=b$.

For two based actions $A,B$, choose a rational normalizer point $n$ with
action $τ$ carrying $ν_A$ into the chamber of $ν_B$ by
`exists_normalizing_sign_eq`. Compare $τσ_A$ and $σ_Bτ$. They come from the
rational corrections $ng_A$ and $g_Bθ(n)$ respectively. The first sends
$ν_A$ to $τν_A$ since $σ_A$ fixes $ν_A$. The second sends it to the same
chamber, since $σ_B$ permutes the relative roots and fixes $ν_B$.
The uniqueness argument gives the desired intertwining identity.
