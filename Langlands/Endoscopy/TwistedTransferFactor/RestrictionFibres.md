# Fibres of restriction and twisted a-data

`RestrictionFibresStatement` identifies the fibres of restriction of absolute roots with the orbits of the twist. For a connected reductive group, the absolute roots are exactly the transported pinned roots, and invariant absolute $a$-data are precisely the pullbacks on these roots of $a$-data on the full restricted set.

## The correspondence

Fix a [splitting frame](SplittingPath.md) $X$ over a separable closure $K/F$. Write $\alpha_j$ for the transported root of index $j$, $\pi(j)$ for its [restriction](RestrictedGauge.md) to $S=\ker(\theta-1)$ and $p$ for the frame's permutation of the absolute roots. The first assertion reads

$$
\pi(j)=\pi(k)\quad\Longleftrightarrow\quad k=p^n(j)\text{ for some } n\ge 0.
$$

In the second assertion $b$ is any function from geometric characters of $T$ to $K^\times$. It satisfies the usual Galois and negation laws on the actual roots of $T$ and is invariant under the twist on those roots exactly when $b(\alpha_j)=A(\pi(j))$ for all $j$, for some $A$ satisfying the two laws on the restricted roots. Values outside the root sets are immaterial. No equality between $A(\beta)$ and $A(2\beta)$ is imposed.

## Origin

This is the orbit assertion of Steinberg as recalled by Kottwitz and Shelstad and the resulting identification of twisted $a$-data. The formulation uses a supplied frame and the whole fixed subgroup. The original simply connected situation has a torus as the fixed subgroup by [PinnedFixedStatement](PinnedFixed.md).

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§3.1–3.2 pp. 5–6, Theorem 3.1.1(4) and comparison of twisted a-data with restricted a-data.
