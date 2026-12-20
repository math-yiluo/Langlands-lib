import Langlands.Endoscopy.Weighted.DiagramLieFactor
import Langlands.Endoscopy.Weighted.DiagramScalar

/-! # Relative splitting coordinates of the descent scalar -/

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

namespace LieSplitting
variable {L₀ : ℂˣ} (i : OrbitEmbedding (p.orbit χ L₀) t) (g₀ : J)

/-- Quotient of the two pinned products with the discrepancy of the
conjugators, expressed in the ambient simply connected group. -/
def difference (σ : Γ) : J :=
  t.sc (t.r σ) * t.n σ * (i.incl p.g)⁻¹ * (g₀⁻¹ * σ • g₀) * i.incl p.g *
    (i.incl ((p.r σ).val * p.n σ))⁻¹

theorem relative_coord (h : t.g = g₀ * i.incl p.g) (σ : Γ) :
    t.sc ((t.relative i.j p.inverse).1 σ) = p.difference t χ i g₀ σ := by
  change t.sc (t.v σ * i.j.incl ((p.orbit χ L₀).e (p.raw σ))⁻¹) = _
  rw [map_mul, map_inv, map_inv, i.restrict, t.coord, h, smul_mul', ← i.equivariant]
  unfold difference raw
  simp only [map_mul, map_inv]
  group

theorem relative_eq_one (h : t.g = g₀ * i.incl p.g) (σ : Γ) (hσ : σ • g₀ = g₀)
    (hn : t.sc (t.r σ) * t.n σ = i.incl ((p.r σ).val * p.n σ)) :
    (t.relative i.j p.inverse).1 σ = 1 := by
  apply t.sc_injective
  rw [p.relative_coord t χ i g₀ h, difference, hσ, hn, map_one]
  group

end LieSplitting

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R) [CharZero K] (ε : rationalPoints S.toGrp)
  (j : KernelTorusMap A₀ C₀)

/-- Remainder on the two normalizing cosets, for a fixed pair of
pinnings. It contains no toral Lie coordinate or refinement element. -/
def relativeConstant : ℂ :=
  (q.leading ε : ℂ) * typeThreeCorrection q.factor *
    ((Q.pair (t.relative j p.inverse) Z.representative)⁻¹ : ℂˣ)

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
  (c : DiagramRootCover C) (Y : K ⊗[ℤ] H.Y) (hz : q.InRootFields (C.lieImage Y))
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
theorem lieOrbit_scalar (htame : ∀ i, TameRootCharacter (q.χ i)) :
    (OrbitEmbedding.scalar Q Z q.factor (R.value (ε * g)) (q.regular hr) lam₁ lamZ
      (q.lieOrbit p χ c Y hz hY) t δ γ₀ : ℂ) =
      q.relativeConstant Q t Z p ε j * (((lam₁.value δ)⁻¹ * lamZ.value γ₀ : ℂˣ) : ℂ) := by
  have hne := q.lieProduct_ne_zero ε hexp hc hs hb ho hn hε hX hg hr
  have hbase := q.lieOrbit_base p χ c Y hz hY ε h hroots X hspl x y hx hy ha ht hne
  rw [q.scalar_eq Q t Z j p.inverse p.inverse_lc ε hexp hc hs hb ho hn hε hX hg hr
    lam₁ lamZ δ γ₀ (q.lieOrbit p χ c Y hz hY) hreg hχ hbase htame, relativeConstant]
  simp only [Units.val_mul]
  ac_rfl

variable [TopologicalSpace W] [TopologicalSpace U'] [CompactSpace Γ]
  {Λ A₁ Q₁ : Type*} [CommGroup Λ] [Group A₁] [Group Q₁] {φ : Monoid.End Q₁}

include hexp hc hs hb ho hn hε hreg in
/-- Integral test using the difference in the ambient simply connected
group. The two individual splitting cocycles may be ramified. -/
theorem relativeConstant_one
    {L₀ : ℂˣ} (i : OrbitEmbedding (p.orbit χ L₀) t) (hj : j = i.j)
    (g₀ : J) (hpin : t.g = g₀ * i.incl p.g)
    (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (u : R.rootField i), ‖u‖ = 1 → q.χ i u = 1)
    (ha : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (P₀ : PointReciprocity Q Λ) (hZ : ∀ i ∈ P₀.inertia, Z.t i = 1)
    (I : IntegralFrobenius Γ A₁ φ) (hl : LangSurjective φ) (f : A₁ →* U)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = C₀.act₀ σ (f a))
    (hd : ∀ a, P₀.val (C₀.d (f a)) = 1) (hlc : IsLocallyConstant t.v)
    (hint : ∀ σ, p.difference t χ i g₀ σ ∈ Set.range (t.sc.comp f))
    (hfixed : ∀ σ ∈ I.inertia, σ • g₀ = g₀)
    (hprod : ∀ σ ∈ I.inertia, t.sc (t.r σ) * t.n σ = i.incl ((p.r σ).val * p.n σ))
    (hv : P₀.val t.ν = 1) : q.relativeConstant Q t Z p ε j = 1 := by
  subst j
  have hmem (σ : Γ) : (t.relative i.j p.inverse).1 σ ∈ Set.range f := by
    obtain ⟨a, ha⟩ := hint σ
    exact ⟨a, t.sc_injective (ha.trans (p.relative_coord t χ i g₀ hpin σ).symm)⟩
  have hi (σ) (hσ : σ ∈ I.inertia) := p.relative_eq_one t χ i g₀ hpin σ (hfixed σ hσ) (hprod σ hσ)
  have hp := P₀.integral (t.relative_cycle i.j p.inverse p.inverse_lc hreg) Z.cycle hZ I hl f hf
    he hd (t.relative_lc i.j p.inverse p.inverse_lc hlc) hmem hi
    (by change P₀.val (t.ν * 1) = 1; rwa [mul_one])
  obtain ⟨hlead, hcorr⟩ := q.normalization ε hexp hc hs hb ho hn hε hperiod hu ha hb'
  rw [relativeConstant, hlead, hcorr, hp]
  simp

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
