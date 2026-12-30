# Proper transfer on the source tests of one family

`ProperDescentStatement` gives the `LocalPacket.LiftedAt` alternative of
`CoefficientComparison` for a fixed level and class. It is a derived step
toward the symmetric Hecke comparison in Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2,
(1.5.3)–(1.5.5), and the unitary comparison in Mok, arXiv:1206.0882v5,
pp. 34–35, Theorem 2.5.2, (2.5.1)–(2.5.8). The label has empty copy
type at this site. This hypothesis concerns an ambient label and does
not assign zero multiplicity to a discrete parameter of the target group.

`ProperDescent.Factors` uses a simultaneous family and its realization
at the actual places. `Products` identifies the four component factors.
The distinguished source tests span the local test space. For each
component $x$, compare the operator factors at $x$ to the endoscopic
factors at $s x$, with a scalar $\alpha$ at the distinguished place and
scalars $\beta_j$ elsewhere. Require the comparison on distinguished
source tests and on each member of the finite window of every complementary
test. The extra unramified scalars are one, and $\alpha$ times the product
of the auxiliary and infinite scalars is one.

In one topology on the complementary tests, the transported products
have dense complex span and all the complementary component forms are
continuous. The `PureDescent` hypotheses use this very family. They
include at most one regular element per fibre, product and continuity
conditions there when present, and the based representative, translation,
common Levi and product conditions for fibres with elliptic representatives.
These product conditions still test every distinguished local argument.

`ProperDescent.Regrouping` retains the active datum of weight one and the
same outer subgroup index in the two diagrams. For each symmetric level
test it requires the regular diagram for the selected inducing fibre at
$(t,c)$, and a matching family with the elliptic diagram for the stable
class rows. These are independent inputs. The finite-place product,
adjoint sign and sigma results are supplied as well. Linear extension at
the distinguished place permits `LocalBalanceStatement` to supply
reciprocal factors. `PureDescentStatement` supplies both fibre identities.
Together these suffice for the lifting conclusion. The criterion does
not construct the diagrams or prove the global multiplicity formula.
