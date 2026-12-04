# Killing a derived class by lifting a cycle

Let \(\mathcal C\) be an abelian category with enough injectives, \(R\) a
commutative ring, \(I\) an injective resolution of an object \(F\), and
\(\Gamma, \Delta : \mathcal C \to R\text{-Mod}\) additive functors that
preserve finite limits. Write \(Z^q(I)\) for the cycles of degree \(q\) of the
cochain complex of \(I\).

## Declarations

- `classOfCycle I Γ q : Γ(Z^q(I)) ⟶ (R^q Γ)(F)` is the composite
  \(\Gamma(Z^q(I)) \cong Z^q(\Gamma(I)) \to H^q(\Gamma(I)) \cong (R^q\Gamma)(F)\).
  The first isomorphism holds because \(\Gamma\) preserves the kernel that
  defines the cycles. The second map is the projection to homology. The last
  isomorphism is the inverse of `InjectiveResolution.isoRightDerivedObj`.
- `classOfCycle_surjective`: this map is surjective. The projection to
  homology is a cokernel, hence an epimorphism of modules.
- `epi_toCycles_succ I n`: the differential \(I^n \to Z^{n+1}(I)\) is an
  epimorphism, by exactness of the resolution in degree \(n + 1\).
- `degreeOneCycles I` is the short complex
  \(F \to I^0 \to Z^1(I)\) formed by the augmentation and the differential.
  `degreeOneCycles_shortExact` proves that it is short exact. The augmentation
  is the kernel of \(I^0 \to I^1\), hence of \(I^0 \to Z^1(I)\), and the second
  map is an epimorphism by `epi_toCycles_succ`.
- `rightDerived_app_eq_zero_of_lift τ n c b hb`: let
  \(\tau : \Gamma \to \Delta\) be a natural transformation,
  \(c \in \Gamma(Z^{n+1}(I))\) and \(b \in \Delta(I^n)\). If the differential
  sends \(b\) to \(\tau(c)\) in \(\Delta(Z^{n+1}(I))\), then the induced map
  \(R^{n+1}\Gamma(F) \to R^{n+1}\Delta(F)\) sends the class of \(c\) to zero.

## Proof of the vanishing

The map `NatTrans.rightDerived τ (n + 1)` is computed on the resolution
\(I\) as the map induced on homology by \(\tau\) applied to \(I\)
(`InjectiveResolution.rightDerived_app_eq`). Naturality of the cycle
isomorphisms sends the class of \(c\) to the homology class of the cycle
\(\tau(c)\) of \(\Delta(I)\). By hypothesis this cycle is the image of \(b\)
under the map from \(\Delta(I^n)\) to the cycles. Such a cycle is a boundary,
so its homology class is zero.
