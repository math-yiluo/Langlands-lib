import Langlands.Endoscopy.Weighted.PinnedNormalizers

/-! # The relative pinning scalar under a map of covers -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {U V J J' Y S X A : Type*} [CommGroup U] [CommGroup V] [Group J] [Group J']
  [MulDistribMulAction Γ J] [MulAction Γ Y] {B : TwistedSpace J' Y} {π : J →* J'}
  {C : TorusComplex Γ U V} {t : PinnedTorus C B π}
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X]
  {x : MulAction.fixedPoints Γ X} [CommGroup A] [MulDistribMulAction Γ A]
  {p : LieSplitting S x A} {χ : LocallyConstantH1 Γ A →* ℂˣ} {z : ℂˣ}
  {U₁ V₁ J₁ J₁' Y₁ S₁ X₁ A₁ : Type*} [CommGroup U₁] [CommGroup V₁] [Group J₁] [Group J₁']
  [MulDistribMulAction Γ J₁] [MulAction Γ Y₁] {B₁ : TwistedSpace J₁' Y₁} {π₁ : J₁ →* J₁'}
  {C₁ : TorusComplex Γ U₁ V₁} {t₁ : PinnedTorus C₁ B₁ π₁}
  [Group S₁] [MulDistribMulAction Γ S₁] [MulAction Γ X₁] [MulAction S₁ X₁] [SMulDistribClass Γ S₁ X₁]
  {x₁ : MulAction.fixedPoints Γ X₁} [CommGroup A₁] [MulDistribMulAction Γ A₁]
  {p₁ : LieSplitting S₁ x₁ A₁} {χ₁ : LocallyConstantH1 Γ A₁ →* ℂˣ} {z₁ : ℂˣ}
  {i : OrbitEmbedding (p.orbit χ z) t} {i₁ : OrbitEmbedding (p₁.orbit χ₁ z₁) t₁}
  {f : C.Map C₁}

/-- A map on rational pinning coordinates. Only the images of the Lie
coroot products and the two normalizer words have to be compared. The
whole Lie stabilizer need not map into the smaller cover. -/
structure RelativeCoverMap (i : OrbitEmbedding (p.orbit χ z) t)
    (i₁ : OrbitEmbedding (p₁.orbit χ₁ z₁) t₁) (f : C.Map C₁) where
  φ : J →* J₁
  equiv : ∀ σ : Γ, ∀ g, φ (σ • g) = σ • φ g
  torus : ∀ u, φ (t.based u) = t₁.based (f.f₀ u)
  ambient : ∀ σ, φ (t.basedWord σ) = t₁.basedWord σ
  inner : ∀ σ, φ (p.basedWord t χ i σ) = p₁.basedWord t₁ χ₁ i₁ σ
  outerRoot : ∀ σ, f.f₀ (t.r σ) = t₁.r σ
  innerRoot : ∀ σ, f.f₀ (i.j.incl (p.e (p.r σ))) = i₁.j.incl (p₁.e (p₁.r σ))
  shift : U₁
  discrepancy : p₁.discrepancy t₁ χ₁ i₁ = t₁.based shift * φ (p.discrepancy t χ i)
  point : t₁.ν = f.f₁ t.ν * C₁.d shift

namespace RelativeCoverMap
variable (R : RelativeCoverMap i i₁ f)

theorem cochain (σ : Γ) : (t₁.relative i₁.j p₁.inverse).1 σ =
    f.f₀ ((t.relative i.j p.inverse).1 σ) * (R.shift⁻¹ * C₁.act₀ σ R.shift) := by
  have he : normalizerRatio σ (t₁.basedWord σ) (p₁.basedWord t₁ χ₁ i₁ σ)
      (R.φ (p.discrepancy t χ i)) = t₁.based (f.f₀ ((t.relative i.j p.inverse).1 σ /
        t.r σ * i.j.incl (p.e (p.r σ)))) := by
    rw [← R.torus,p.normalizers]
    simp only [normalizerRatio,map_mul,map_inv,R.ambient,R.inner,R.equiv]
  have e := p₁.normalizers t₁ χ₁ i₁ σ
  rw [R.discrepancy,normalizerRatio_boundary _ _ _ _ _ _ _ _ he (t₁.based_action σ R.shift),
    map_mul f.f₀,map_div,R.innerRoot,R.outerRoot] at e
  have eq := t₁.based_injective e
  apply mul_right_cancel (b := (t₁.r σ)⁻¹ * i₁.j.incl (p₁.e (p₁.r σ)))
  rw [← mul_assoc,← div_eq_mul_inv,eq]
  rw [div_eq_mul_inv,mul_assoc (f.f₀ _),mul_right_comm]

theorem boundary : t₁.relative i₁.j p₁.inverse =
    f.push (t.relative i.j p.inverse) * C₁.boundary R.shift := by
  refine Prod.ext (funext R.cochain) ?_
  change t₁.ν * 1 = f.f₁ (t.ν * 1) * C₁.d R.shift
  rw [mul_one,mul_one,R.point]

end RelativeCoverMap

variable {W : Type*} [Group W] {L M P Q L₁ M₁ P₁ Q₁ : Type*}
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group L₁] [Group M₁] [MulDistribMulAction W L₁] [MulDistribMulAction W M₁]
  [CommGroup P] [CommGroup Q] [CommGroup P₁] [CommGroup Q₁]
  {D : TorusComplex W P Q} {D₁ : TorusComplex W P₁ Q₁}
  {ρ : L →* M} {ρ₁ : L₁ →* M₁} {Z : WeilTorus D ρ} {Z₁ : WeilTorus D₁ ρ₁}
  {e : D₁.Map D}

/-- The dual map takes the two Weil lifts in the opposite direction.
The second lift and the adjoint point allow the same torus conjugation. -/
structure WeilCoverMap (Z₁ : WeilTorus D₁ ρ₁) (Z : WeilTorus D ρ) (e : D₁.Map D) where
  φ : L₁ →* L
  torus : ∀ u, φ (Z₁.sc u) = Z.sc (e.f₀ u)
  shift : P
  first : ∀ w, Z.p w = φ (Z₁.p w)
  second : ∀ w, Z.q w = Z.sc shift * φ (Z₁.q w) * (w • Z.sc shift)⁻¹
  point : Z.ad Z.s = ρ (Z.sc shift) * Z.ad (e.f₁ Z₁.s) * (Z.θ (ρ (Z.sc shift)))⁻¹
  comm : Commute (ρ (Z.sc shift)) (Z.ad (e.f₁ Z₁.s))

namespace WeilCoverMap
variable (R : WeilCoverMap Z₁ Z e)

theorem cochain (w : W) : Z.t w = e.f₀ (Z₁.t w) * (R.shift⁻¹ * D.act₀ w R.shift) := by
  apply Z.sc_injective
  rw [mul_comm (e.f₀ _),mul_comm R.shift⁻¹,mul_right_comm]
  rw [Z.coord,R.second,map_mul,map_mul,map_inv,Z.action,← R.torus,
    Z₁.coord,map_mul,map_inv,R.first]
  group

theorem boundary : Z.representative = e.push Z₁.representative * D.boundary R.shift := by
  refine Prod.ext (funext R.cochain) ?_
  change Z.s = e.f₁ Z₁.s * D.d R.shift
  apply Z.ad_injective
  rw [R.point,R.comm.eq,map_mul,Z.differential,mul_assoc]

end WeilCoverMap

namespace RelativeCoverMap
variable (R : RelativeCoverMap i i₁ f) (T : WeilCoverMap Z₁ Z e)
  {B₀ : TorusComplex.Pairing C D} {B₂ : TorusComplex.Pairing C₁ D₁}
  (hn : TorusComplex.Natural f e B₀ B₂)
  (hr : C.regular (t.relative i.j p.inverse).1) (hr₁ : C₁.regular (t₁.relative i₁.j p₁.inverse).1)
include R T hn hr hr₁

theorem pairing : B₀.pair (t.relative i.j p.inverse) Z.representative =
    B₂.pair (t₁.relative i₁.j p₁.inverse) Z₁.representative := by
  have hx := t.relative_cycle i.j p.inverse p.inverse_lc hr
  have hy := t₁.relative_cycle i₁.j p₁.inverse p₁.inverse_lc hr₁
  have hz := Z.cycle
  rw [T.boundary] at hz
  rw [R.boundary] at hy
  rw [T.boundary,B₀.change_right _ _ _ hx (e.cycle Z₁.cycle) hz,hn _ _ hx Z₁.cycle,
    R.boundary,B₂.change_left _ _ _ (f.cycle hx) Z₁.cycle hy]

/-- On the same root diagram and semisimple point the leading root
product and the type-three correction are identical. -/
theorem relativeConstant {D₀ D' E₀ A₀ B' H₀ G₀ : BasedDatum.{0,0,0}}
    {T₀ : DiagramTorusMaps D₀ D' E₀ A₀ B'} {P₀ : DiagramRootTable T₀}
    {C₀ : DiagramAmbient P₀ H₀ G₀} {F K : Type} [Field F] [NormedField K] [Algebra F K] [CharZero K]
    {S₀ : CommGroupScheme (Spec (CommRingCat.of F))} {R₀ : DiagramRootChart C₀ K S₀}
    (q : DiagramTransferRoots R₀) (ε : rationalPoints S₀.toGrp) :
    q.relativeConstant B₀ t Z p ε i.j = q.relativeConstant B₂ t₁ Z₁ p₁ ε i₁.j := by
  unfold DiagramTransferRoots.relativeConstant
  rw [R.pairing T hn hr hr₁]

end RelativeCoverMap
end Langlands.Endoscopy.Weighted
