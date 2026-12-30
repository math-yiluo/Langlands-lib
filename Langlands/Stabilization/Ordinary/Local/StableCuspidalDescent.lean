import Langlands.Stabilization.Ordinary.Local.OrdinaryDescentFactors
import Langlands.Stabilization.Ordinary.Local.EllipticFibreAnnihilator

/-! # Stable regular descent on elliptic tests -/

open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Data for the regular stable descent formula (7.3) through a proper Levi
of the source Levi, with the same input point on all lower rows. -/
structure StableRegularDescent {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L) (B : LocalSystemB X)
    (laws : DescentLaws.{0}) (A : SourceLevi M R) (r : A.L.regular) where
  V : Type
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  aG : Submodule ℝ V
  aM : Submodule ℝ V
  aR : Submodule ℝ V
  gm : aG ≤ aM
  strict : aM < aR
  Z : Type
  [group : Group Z]
  ZG : Subgroup Z
  ZM : Subgroup Z
  Λ : Type
  [terms : Fintype Λ]
  aL : Λ → Submodule ℝ V
  gl : ∀ l, aG ≤ aL l
  lr : ∀ l, aL l ≤ aR
  ZL : Λ → Subgroup Z
  Y : Λ → SourceSpace F
  upper : ∀ l, SourceLevi X (Y l)
  lower : ∀ l, SourceLevi (Y l) R
  chain : ∀ l x, (upper l).L.chart.j ((lower l).L.chart.j x) = L.L.chart.j (A.L.chart.j x)
  proper : ∀ l, aL l ≠ aG → (upper l).L.IsProper
  regular : ∀ l, r.val ∈ (lower l).L.regular
  triplet : ∀ l, LocalTriplet (Y l)
  rows : ∀ l, StableInputs (triplet l) (lower l)
  system : ∀ l, LocalSystemB (Y l)
  descent : S.integral B (stableRow M.tests (sourceRows M S.levi) (A.L.ambient r)) =
    ∑ l, (descentE aG aR aM (aL l) ZG ZM (ZL l) : ℂ) •
      ((upper l).constant laws).dualMap
        ((rows l).integral (system l) (stableRow R.tests (sourceRows R (rows l).levi) r.val))

attribute [instance] StableRegularDescent.norm StableRegularDescent.inner
  StableRegularDescent.finite StableRegularDescent.group StableRegularDescent.terms

/-- Regular stable rows agree within the same stable class. Nonelliptic
regular inputs vanish against elliptic tests under the indicated descent formulas. -/
def StableCuspidalDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (S : StableInputs t L) (B : LocalSystemB X)
    (D : StableClassParameter M) (laws : DescentLaws.{0}),
    let s := stableRow M.tests (sourceRows M S.levi)
    (∀ p q : Regular M.α, D.P.value p.val = D.P.value q.val → s p = s q) ∧
    ∀ {I : Type} {Y : I → SourceSpace F} (A : ∀ i, SourceLevi M (Y i)), M.LeviCover Y A →
      (∀ i (r : (A i).L.regular), (A i).L.ambient r ∈ L.L.regular →
        Nonempty (StableRegularDescent S B laws (A i) r)) →
      ∀ p ∈ L.L.regular, ¬ EllipticAt M.α p.val → ∀ f ∈ X.elliptic, S.integral B (s p) f = 0

end Langlands.Stabilization.Ordinary.Local
