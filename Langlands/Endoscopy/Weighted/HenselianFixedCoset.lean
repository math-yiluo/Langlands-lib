import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Dynamic.IntegralLimitStatement
import Langlands.GroupScheme.Torus.Maximal

/-! # Fixed cosets over strictly Henselian discrete valuation rings

The fixed-coset assertion of Waldspurger, *L'endoscopie tordue n'est pas si tordue*,
Lemma 5.7(i), over a strictly Henselian Noetherian valuation ring `R` with fraction field `K`
of characteristic zero, together with a decomposition of it along the Iwasawa factorization
`G(K) = M(R) · P_G(λ)(K)` attached to an integral cocharacter `λ` of the fixed group.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- **Fixed cosets over a strictly Henselian discrete valuation ring.** Let `R` be a strictly
Henselian Noetherian valuation ring with fraction field `K` of characteristic zero, `G` a
connected reductive group over `K` with reductive model `M` over `R`, and `α` an automorphism of
`G` of finite order `m`, with `m` invertible in `R`, that extends to an automorphism of `M`. Let
`i : D ⟶ G` be the neutral component of the fixed points of `α`, and let `N` be a reductive model
of `D` that maps to `M` as a closed subgroup over `i`. Every `x ∈ G(K)` with `x⁻¹ α(x) ∈ M(R)`
lies in `D(K) M(R)`. -/
def HenselianFixedCosetStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [IsNoetherianRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive G →
    ∀ (M : IntegralModel R K G), IsReductive M.group →
    ∀ (α : Aut G) (m : ℕ), 0 < m → IsUnit (m : R) → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (N : IntegralModel R K D) (e : N.Hom M i), IsReductive N.group → IsClosedSubgroup e.hom →
    ∀ x : rationalPoints G, x⁻¹ * rationalPoints.map α.asIso.hom x ∈ M.integralPoints →
      ∃ (d : rationalPoints D) (k : rationalPoints G), k ∈ M.integralPoints ∧
        x = rationalPoints.map i d * k

/-- **An integral cocharacter of the fixed group with split integral centralizer.** In the
setting of `HenselianFixedCosetStatement` (without the integrality of `α`), the reductive model
`N` of the fixed group has a cocharacter `χ` over `R` whose generic fibre `λ`, read in `G` through
`M`, has as centralizer `Z_G(λ)` the generic fibre of a split torus `T_R` over `R` that is a
closed subgroup of `M`. Over the strictly Henselian ring `R`, `N` has a split maximal torus `S`;
the centralizer in `G` of its generic fibre is a maximal torus `T` by Steinberg's theorem on
quasi-semisimple automorphisms; the centralizer of `S` in `M` is reductive over `R`, and a split
maximal torus `T_R` of it has generic fibre `T`; a cocharacter of `S` outside the finitely many
root kernels has centralizer `T`. -/
def HenselianFixedCosetRegularCocharacterStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [IsNoetherianRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive G →
    ∀ (M : IntegralModel R K G), IsReductive M.group →
    ∀ (α : Aut G) (m : ℕ), 0 < m → α ^ m = 1 →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (N : IntegralModel R K D) (e : N.Hom M i), IsReductive N.group → IsClosedSubgroup e.hom →
    ∃ (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ N.group)
      (T : CommGroupScheme (Spec (CommRingCat.of R))) (t : T.toGrp ⟶ M.group),
      IsSplitTorus T.toGrp ∧ IsClosedSubgroup t ∧
        (Dynamic.centralizer (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) (χ ≫ e.hom) ≫
          M.genericIso.hom)).IsRepresentedBy
          ((GroupScheme.baseChange (Spec.algebraMap R K)).map t ≫ M.genericIso.hom)

/-- **The torus case.** In the setting of `HenselianFixedCosetStatement`, let `λ` be an
`α`-fixed cocharacter of `G` that is the generic fibre of a cocharacter of `M` and whose
centralizer `Z_G(λ)` is the generic fibre of a split torus over `R` that is a closed subgroup of
`M`. Every `z ∈ Z_G(λ)(K)` with `z⁻¹ α(z) ∈ M(R)` is
`d z₀` with `d ∈ D(K) ∩ Z_G(λ)(K)` and `z₀ ∈ M(R)`. -/
def HenselianFixedCosetTorusStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [IsNoetherianRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive G →
    ∀ (M : IntegralModel R K G), IsReductive M.group →
    ∀ (α : Aut G), (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
      (lam : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G),
      Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam →
      lam ≫ α.asIso.hom = lam →
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of R))) (t : T.toGrp ⟶ M.group),
        IsSplitTorus T.toGrp ∧ IsClosedSubgroup t ∧
          (Dynamic.centralizer lam).IsRepresentedBy
            ((GroupScheme.baseChange (Spec.algebraMap R K)).map t ≫ M.genericIso.hom)) →
    ∀ z ∈ (Dynamic.centralizer lam).carrier (Over.mk (𝟙 _)),
      z⁻¹ * rationalPoints.map α.asIso.hom z ∈ M.integralPoints →
      ∃ d : rationalPoints D,
        rationalPoints.map i d ∈ (Dynamic.centralizer lam).carrier (Over.mk (𝟙 _)) ∧
          (rationalPoints.map i d)⁻¹ * z ∈ M.integralPoints

/-- **The unipotent case.** In the setting of `HenselianFixedCosetStatement`, let `λ` be an
`α`-fixed cocharacter of `G` that is the generic fibre of a cocharacter of `M`. Every
`u ∈ U_G(λ)(K)` with `u⁻¹ α(u) ∈ M(R)` lies in `D(K) M(R)`. -/
def HenselianFixedCosetUnipotentStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [IsNoetherianRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive G →
    ∀ (M : IntegralModel R K G), IsReductive M.group →
    ∀ (α : Aut G) (m : ℕ), 0 < m → IsUnit (m : R) → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
      (lam : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G),
      Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam →
      lam ≫ α.asIso.hom = lam →
    ∀ u ∈ (Dynamic.unipotent lam).carrier (Over.mk (𝟙 _)),
      u⁻¹ * rationalPoints.map α.asIso.hom u ∈ M.integralPoints →
      ∃ d : rationalPoints D, (rationalPoints.map i d)⁻¹ * u ∈ M.integralPoints

/-- The fixed-coset assertion over a strictly Henselian discrete valuation ring follows from
integrality of limits, the regular integral cocharacter, the torus case and the unipotent
case. -/
def HenselianFixedCosetReductionStatement : Prop :=
  GroupScheme.Dynamic.IntegralLimitStatement.{u} →
    HenselianFixedCosetRegularCocharacterStatement.{u} →
    HenselianFixedCosetTorusStatement.{u} →
    HenselianFixedCosetUnipotentStatement.{u} →
    HenselianFixedCosetStatement.{u}

end Langlands.Endoscopy.Weighted
