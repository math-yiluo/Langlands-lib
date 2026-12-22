import Langlands.Endoscopy.Weighted.DiagramRelative
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieFactor

/-! # The relative scalar for a covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {Γ W U V U' V' J J' Y' L M : Type*} [Group Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex Γ U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

variable {S₀ Y₀ A₀ : Type*} [TopologicalSpace Γ] [Group S₀]
  [MulDistribMulAction Γ S₀] [MulAction Γ Y₀] [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀]
  {x₀ : MulAction.fixedPoints Γ Y₀} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Γ A₀ →* ℂˣ)

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R) [CharZero K] (ε : rationalPoints S.toGrp)
  (j : KernelTorusMap A₀ C₀)

variable [IsAffineHom S.toGrp.X.hom]
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]
  (hexp : TorusExponentialStatement.{0}) (hc : Continuous (algebraMap F K))
  (hs : IsSplitTorus (baseChanged F K S.toGrp)) (hb : WaldspurgerGroupBound F S.toGrp)
  (ho : 2 < residueChar F) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)
  {X : Additive (lieKernel S.toGrp F)} {g : rationalPoints S.toGrp}
  (hX : IsTopNilpotent S.toGrp X) (hg : IsLieExponential S.toGrp X g)
  (hr : DiagramGroupRegular C (R.point (ε * g)))
  (h : DiagramFolding C) (hroots : HasDiagramCentralizerRoots C (R.point ε))
  (c : DiagramLeviRoots R) (Y : K ⊗[ℤ] H.Y) (hz : q.InRootFields (C.lieImage Y))
  (hY : ToralRegular (diagramToralPoint E K (C.h.toLinearMap.baseChange K Y)))
  {u : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
  {v : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
  (hspl : IsDiagramSplitting K C u v) (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D')
  (hx : ∀ ξ, torusDifferential K S (R.coord ξ) X =
      diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) ξ)
  (hy : Y = diagramBarredCoordinates K C (u x, (v y).1))
  (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
  (ht : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1)
  {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (γ₀ : X₂)
  (hreg : C₀.regular (t.relative j p.inverse).1)
  (hχ : j.character Q Z.cycle = χ)

include hexp hc hs hb ho hn hε hX hg hr h hroots hspl hx hy ha ht hreg hχ in
/-- Absolute scalar for the matched Lie factor, retaining the two
extended character values off the normalizing cosets. -/
theorem leviLieOrbit_scalar (htame : ∀ i, TameRootCharacter (q.χ i)) :
    (OrbitEmbedding.scalar Q Z q.factor (R.value (ε * g)) (q.regular hr) lam₁ lamZ
      (q.leviLieOrbit p χ c Y hz hY) t δ γ₀ : ℂ) =
      q.relativeConstant Q t Z p ε j * (((lam₁.value δ)⁻¹ * lamZ.value γ₀ : ℂˣ) : ℂ) := by
  have hne := q.lieProduct_ne_zero ε hexp hc hs hb ho hn hε hX hg hr
  have hbase := q.leviLieOrbit_base p χ c Y hz hY ε h hroots X hspl x y hx hy ha ht hne
  rw [q.scalar_eq Q t Z j p.inverse p.inverse_lc ε hexp hc hs hb ho hn hε hX hg hr
    lam₁ lamZ δ γ₀ (q.leviLieOrbit p χ c Y hz hY) hreg hχ hbase htame, relativeConstant]
  simp only [Units.val_mul]
  ac_rfl

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
