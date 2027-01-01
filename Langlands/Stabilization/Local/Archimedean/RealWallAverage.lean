import Langlands.Stabilization.Local.Archimedean.RealWallFactors

/-! # Averaging the wall factors over the dual centre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.Archimedean
open Langlands.Endoscopy GeometricTransfer
open scoped RealStable

/-- Component groups and the pairing for one nonsplit inner form.
`Z` is the centre on the rank-one simply connected dual side, `C` the
central component group and `B` the torus component group of IX.4.2 (19).
Lifts `u` need only be multiplicative modulo the annihilator. -/
structure WallPairing (T : Type) [Group T] where
  Z : Type
  C : Type
  B : Type
  [zGroup : Group Z]
  [cGroup : Group C]
  [bGroup : Group B]
  centre : Z →* C
  torus : C →* B
  kernel : ∀ z, torus (centre z) = 1
  H : Type
  trivial : H
  pairing : H → Z →* ℂˣ
  detects : ∀ h, pairing h = 1 → h = trivial
  classOfForm : H
  nonsplit : classOfForm ≠ trivial
  character : C →* ℂˣ
  natural : ∀ z, character (centre z) = pairing classOfForm z
  u : T → C
  lift : ∀ c, torus c = 1 → ∃ t, character (u t) = character c
  mul : ∀ s t, character (u (s * t)) = character (u s) * character (u t)

variable {T J : Type} [Fintype T] [Fintype J]

/-- The inverse index in IX.4.2 or the reciprocal of `m` in IX.4.5. -/
def wallIndex (T : Type) [Fintype T] : ℂ := (Fintype.card T : ℂ)⁻¹

def wallAverage (d : J → T → ℂ) : ℂ :=
  (Fintype.card J : ℂ)⁻¹ * ∑ j, wallIndex T * ∑ t, d j t

namespace WallFactorChart
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {X : Type} [TopologicalSpace X]
  {A : WallInversionChart Z R X} {G : MW.KSpace} {F : KOrbital.Data G} {P : KDiagram F}
  {U : ∀ e i, (F i).Rows (P.upper e).E}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : WallFactorChart A P U V)
  (d : ∀ j, D.S j → D.Y → ℂˣ) (s : ∀ j, T → D.S j)

/-- Ratio in IX.4.5 (14). Here `s j t` selects a representative above
the parameter `t` of the larger Levi. -/
def ratio (y : D.Y) (j : A.J) (t : T) : ℂ :=
  (d j (s j t) y : ℂ) * (d j (s j t) (D.lift A.one) : ℂ)⁻¹

def Paired [Group T] : Prop :=
  ∀ y, y ∉ Set.range D.lift → ∃ H : WallPairing T, ∀ j t,
    D.ratio d s y j t = D.ratio d s y j 1 * (H.character (H.u t) : ℂ)

end WallFactorChart

/-- The projection at the original component in IX.4.5 (14)–(18). -/
def WallFactorProjection : Prop :=
  ∀ {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
    {R : ∀ e i, (C i).Rows (Z.upper e).E} {X : Type} [TopologicalSpace X]
    {A : WallInversionChart Z R X} {G : MW.KSpace} {F : KOrbital.Data G} {P : KDiagram F}
    {U : ∀ e i, (F i).Rows (P.upper e).E}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : WallFactorChart A P U V)
    (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)
    (d : ∀ j, D.S j → D.Y → ℂˣ) {T : Type} [Group T] [Fintype T]
    (s : ∀ j, T → D.S j) [DecidableEq D.Y],
    (∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) →
    Function.Injective D.lift → D.Descent d → D.Restriction → D.Paired d s →
    ∀ y, wallAverage (D.ratio d s y) = if y = D.lift A.one then 1 else 0

/-- The finite sums over the dual centre in both jump calculations. -/
def WallAverageIdentities : Prop :=
  ∀ {T J : Type} [Group T] [Fintype T] [Fintype J],
    (∀ (d : J → T → ℂ) (e : J → ℂ), (∀ j t, d j t = e j) →
      wallAverage d = (Fintype.card J : ℂ)⁻¹ * ∑ j, e j) ∧
    (∀ (D : WallPairing T) (d : J → T → ℂ),
      (∀ j t, d j t = d j 1 * (D.character (D.u t) : ℂ)) →
      (∀ j, ∑ t, d j t = 0) ∧ wallAverage d = 0) ∧
    ∀ (O L : ℂ) (B : T → ℂ), B 1 = wallIndex T * (O - L) →
      (∀ t, t ≠ 1 → B t = wallIndex T * O) →
      O - ∑ t, B t = wallIndex T * L

/-- IX.4.2 (9), (18) and IX.4.5 (17), with the inner-form pairing
inputs made explicit. -/
def RealWallAverageStatement : Prop :=
  WallAverageIdentities ∧
    (RealWallInversionStatement → RealWallFactorsStatement → WallFactorProjection)

end Langlands.Stabilization.Local.Archimedean
