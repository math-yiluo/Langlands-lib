# Compatible lifts of places for the global rigid band

T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.3, pp. 25–26 and 29, imposes Conditions 3.3.1 and compatibility of the
lifts in (3.8)–(3.9). The following construction of a family satisfying
these requirements uses [density of conjugates of geometric Frobenius](../../../Galois/FrobeniusDensity.md).

For an index $i$ write $U_i$ for its open normal subgroup of the absolute
Galois group $\Gamma_F$. To realize $\sigma\in\Gamma_F/U_i$, take a lift
$g$ and consider the nonempty open coset $gU_i$. For every prescribed finite
set of excluded primes, `LiftSelection.fresh` finds a finite place $v$
outside that set and $t\in\Gamma_F$ with

$$
t\operatorname{Frob}_v t^{-1}\in gU_i.
$$

Here $\operatorname{Frob}_v$ denotes the image of the chosen geometric
Frobenius lift under the standard map from the local Galois group.

There are countably many pairs $(i,\sigma)$ by `Index.countable` and
finiteness of the quotients. Enumerate them and choose a prime and a
conjugator for each occurrence, excluding all previously chosen primes.
`LiftSelection.select` proves injectivity of the resulting sequence of
primes by induction on the size of the initial segment already used.
Thus the chosen conjugators extend to a function $v\mapsto t_v$ on all
finite places, by taking the identity elsewhere.

Precompose the [standard embedding](../../../Galois/RestrictedRamification/PlaceEmbeddings.md)
at $v$ with $t_v^{-1}$. The decomposition homomorphism for this new
embedding sends the local Frobenius lift to
$t_v\operatorname{Frob}_v t_v^{-1}$ by `decompositionHom_comp`.
The infinite embeddings stay fixed. Now every quotient element belongs to
the image of a chosen decomposition homomorphism, using any occurrence of
its pair in the enumeration (`LiftSelection.exists_covering`).

`admissibleEmbeddings F` selects this family for the number field $F$. The
[construction for fixed embeddings](AdmissibleTower.md) applied to its
covering property produces `admissibleTower F`. The theorem
`admissibleTower_spec` verifies admissibility at every stage of this
exhaustive tower.
