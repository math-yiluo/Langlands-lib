import Langlands.Endoscopy.Classification.OutsideRestriction

/-! # Small invariant levels at bounded and enlarged local parameters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation MeasureTheory HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b a

/-- Test only the compact open levels preserved by the chosen symmetry. -/
def LocalGroup.OnLevels (L : LocalGroup.{g}) (U : OpenSubgroup L.X) (σ : L.X ≃ₜ* L.X)
    (P : L.IdentityTest → Prop) : Prop :=
  ∀ K : OpenSubgroup L.X, ∀ (hc : IsCompact (K : Set L.X)) (hi : K ≤ L.identity),
    K ≤ U → (∀ x ∈ K, σ x ∈ K) → P (L.levelTest K hc hi)

namespace PacketTable.PositivePresentation
variable {W : Type u} [Group W] [TopologicalSpace W]
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension}
    {x : G.PlusParam} (p : PositivePresentation B ν x)

/-- The whole group, or the action of an actual reflection in positive degree. -/
def ResidualSymmetry (c : (connected (B.group p.residual)).X → (connected (B.group p.residual)).X) :
    Prop :=
  let L := B.group p.residual
  ((∀ y, y ∈ L.identity) ∧ c = id) ∨
    (B.C.kind (B.P p.residual).group = .evenO ∧ 0 < p.residual.G.degree ∧
      L.haar.Regular ∧ B.EvenAction p.residual ∧ ∃ D : L.Reflection, c = D.c)

end PacketTable.PositivePresentation

/-- Nonvanishing at one compact open level follows from transfer at the
shifted origin, with residual descent for the enlarged case. -/
def OutsideLevelsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K),
    D.PrincipalCoverage x → D.PointECR1 x → D.PointECR2 x →
    let L := B.group x
    ∀ (U : OpenSubgroup L.X) (σ : L.X ≃ₜ* L.X) (Z : L.IdentityTest → ℂ) (s : ℂ),
      Function.Involutive σ → s ≠ 0 →
      L.OnLevels U σ (fun f => ∃ d, D.TransferValue x
        ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) f d ∧ Z f = s * d) →
      L.DetectsLevel U Z) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} (p : PositivePresentation B ν x)
    {H : Type b} [AddCommGroup H] (q : H →+ (B.P p.residual).family.Full)
    (_hq : Generic.PresentsConnected (B.P p.residual) q)
    (E : T.FieldCharts F) (P : p.PositiveParabolic T) (_he : p.ExtensionRange E)
    [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.group p.residual)).X]
    [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar)),
    D.PrincipalCoverage p.residual → D.PointECR1 p.residual → D.PointECR2 p.residual →
    let M := B.group p.residual
    let L := connected (B.Y.group P.target)
    ∀ (c : (connected M).X → (connected M).X) (U : OpenSubgroup L.X)
      (σ : L.X ≃ₜ* L.X) (Z : L.IdentityTest → ℂ) (s : ℂ),
      p.ResidualSymmetry c → Function.Involutive σ → s ≠ 0 →
      (∀ t : SchwartzBruhat (connected M).X, (∀ y, t (c y) = t y) →
        ∃ d, D.TensorValue p.residual (B.P p.residual).sArthur (M.zeroTest t) d) →
      L.OnLevels U σ (fun f =>
        (∀ m y, C.constant f.val (m, c y) = C.constant f.val (m, y)) ∧
        ∀ (R : B.InducingRow p.residual q) (ha : IsAdmissible (p.linearRep E)) z,
          LeviValue R E P D C ha f z → Z f = s * z) →
      L.DetectsLevel U Z)

end Langlands.Endoscopy.Classification
