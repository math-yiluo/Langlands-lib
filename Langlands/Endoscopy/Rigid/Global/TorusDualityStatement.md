# Global rigid Tate–Nakayama duality for tori

`TorusDualityStatement` states Theorem 3.7.3 of Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
§3.7, p. 47. Fix a number field, embeddings at all places, an admissible
tower for these embeddings, a canonical band class in the sense of
Proposition 3.5.2, and any extension $E$ representing this class. Existence
of the canonical class is a separate statement.

For all torus pairs $Z\to T$ with chosen quotient $T\to T/Z$, there is a
family of additive isomorphisms

$$
\iota_{\dot V}\colon \bar Y[V_{\bar F},\dot V]_{0,+,\mathrm{tor}}
\longrightarrow H^1(P_{\dot V}\to E,Z\to T).
$$

The source uses the absolute place model of the cocharacter limit, and
the target uses continuous cocycles on the extension with the prescribed
restriction to the band. The following three conditions together determine
the whole family uniquely.

* `Natural` requires commutation with morphisms of pairs and their quotient
  tori, as in [TorusFamily](TorusFamily.md).
* [Ordinary](OrdinaryNormalization.md) gives the left square of the first
  diagram. Mapping an ordinary cocharacter class into the rigid group and
  applying $\iota_{\dot V}$ agrees with inflation of its ordinary
  Tate–Nakayama image. The ordinary isomorphism must evaluate by cup product
  with fundamental Tate cocycles on admissible splitting levels.
* [Band](BandNormalization.md) gives the right square. Restriction to the
  band agrees with reduction to residues followed by the inverse of
  Lemma 3.3.6 (pp. 29–30), specified by evaluation at the identity coordinate.

The last conjunct `Localizes` is the second diagram. For every place and
any localizing map to a canonical local extension, localizing the global
image agrees with first applying the cocharacter localization and then the
local isomorphism of Kaletha, *Rigid inner forms of real and p-adic groups*,
§4. The uniqueness clause quantifies over families satisfying the first
three conditions alone.
