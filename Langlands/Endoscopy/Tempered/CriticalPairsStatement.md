# Selecting the restricted comparison pairs

`Langlands.Endoscopy.Tempered.CriticalPairsStatement` specializes the critical identities to the component range `Signs.X A cse` of a fixed simultaneous family $D$. The statement assumes the enumeration and determinant results `CriticalLabelsStatement`, `CriticalReadoutStatement`, `CriticalComponentsStatement`, `ComponentSignsStatement` and `TorusEllipticStatement`. The sign data must have the indicated `Pattern`. For Mok the special determinant flag must be false.

Write $r$ for the number of constituents and $q$ for the number with multiplicity two. `Signs.ArthurPairs` and `Signs.MokPairs` require the following global comparison inputs in their applicable ranges, together with the corresponding `ArthurProducts` or `MokProducts`.

| Pattern | Range | Arthur | Mok |
| --- | --- | --- | --- |
| Regular | $r\ge2$ | `EllipticPair.C` | `EllipticPair q r` at `C`, `loc` |
| Regular | $r=1$ | `DoubledPair.C` | `DoubledPair.C`, `loc` for $q=r=1$ |
| Opposite-type double | $r=1$ | `DoubledPair.Cv` | `DoubledPair.Cv`, `locV` with `odd2 1` |
| Opposite-type double | $r\ge2$ | `ExceptionalPair.C` | `ExceptionalPair (odd2 r)` at `C`, `loc` |
| Good triple | $r\ge1$ | `ExceptionalPair.C` | `ExceptionalPair (odd3 r)` at `C`, `loc` |

The entries denote whole comparison pairs evaluated at the indicated member. In particular the regular singleton still requires a coupled comparison. Arthur requires genericity explicitly on the exceptional rows and on the companion member. The two members can have different component and test universes. For Mok the input must work with each prescribed enumeration with the stated parity and ordering properties. In case two the first constituent is absent from the determinant labels, including when there are no remaining labels.

Off the singleton opposite-type range the conclusion is `ArthurCase` or `MokCase` for the corresponding series. On that range it gives `ArthurCompanion` or `MokCompanion`. It preserves the family, lifts and test spaces throughout. This is a reduction to the comparison identities, vanishing data and factorizations carried by the inputs. It does not construct the global parameters or supply those analytic inputs.

## Sources

The routing between pair types follows from the critical case distinction and the coordinate descriptions in `CriticalSumStatement` and `ProjectedWeakWithCompanionsStatement`.

* Arthur, *The Endoscopic Classification of Representations*, (4.5.11), (4.5.16) and §6.4, pp. 330–332, especially the single opposite-type block on p. 331, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, (5.7.23), (6.2.2), (6.2.10), (6.4.21)–(6.4.22) and §7.4, pp. 201–204, Proposition 7.4.1 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
