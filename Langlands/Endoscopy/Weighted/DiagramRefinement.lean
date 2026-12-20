import Langlands.Endoscopy.Weighted.DiagramTorusMatch
import Langlands.Endoscopy.Weighted.DiagramRelative
import Langlands.Endoscopy.Weighted.OrbitExpansion

/-! # The matched coefficient in the refined sum -/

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
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

namespace DiagramTorusMatch
open OrbitExpansion
variable (m : DiagramTorusMatch R) (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (c : DiagramRootCover C)
  {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (η₀ : X₂)

variable (i : OrbitEmbedding (m.orbit q h p χ c) t) (ct : t.Conjugation)

/-- Absolute twisted coefficient on the matched stable class and zero
off it, with the group point written as an exponential times `η₀`. -/
def groupFactor (e : G₂) (y : Y₀) : ℂ :=
  i.coefficient ct Q Z q.factor (R.value (m.ε * m.g)) (q.regular m.regular)
    lam₁ lamZ δ (B₂.left e η₀) y

variable [TopologicalSpace W]
  {Uₐ Vₐ Gbar I : Type*} [CommGroup Uₐ] [CommGroup Vₐ] [Group Gbar]
  {Cₐ : TorusComplex Γ Uₐ Vₐ} {πₐ : J →* Gbar} {Fₐ : TorusAbelianization Cₐ G₂ πₐ}
  {R₀ S₁ V₁ Y₁ : Type*} [Group R₀] [Group S₁] [MulAction R₀ V₁] [MulAction R₀ Y₁]
  {l : RationalLifts Γ S₀ R₀} {j : R₀ →* G₂}
  {Vᵣ Rbar : Type*} [CommGroup Vᵣ] [Group Rbar] [MulDistribMulAction Γ Rbar]
  {Cᵣ : TorusComplex Γ A₀ Vᵣ} {N : AbelianLift (m.orbit q h p χ c) l Cᵣ Rbar}
  {Bₐ Nₐ Bᵣ Nᵣ : Type*} [CommGroup Bₐ] [CommGroup Nₐ] [CommGroup Bᵣ] [CommGroup Nᵣ]
  {Dₐ : TorusComplex W Bₐ Nₐ} {Dᵣ : TorusComplex W Bᵣ Nᵣ}
  {Pₐ : TorusComplex.Pairing Cₐ Dₐ} {Qᵣ : TorusComplex.Pairing Cᵣ Dᵣ} {ω : G₂ →* ℂˣ}
  (b : CharacterDiagram i Fₐ N j Q Pₐ Qᵣ Z ω)
  (ho : 2 < residueChar F) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : m.ε ^ n = 1)
  (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
  (ht : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1)
  (hreg : C₀.regular (t.relative i.j p.inverse).1)
  (hr : Cₐ.regular 1) {w : (W → Bₐ) × Nₐ} (hZ : Fₐ.HasParameter lamZ.χ Pₐ w)
  (f : Y₁ → Y₀) (hf : ∀ a y, f (a • y) = (l.lift a).val • f y)
  (π₀ : S₁ →* R₀) (pr : V₁ → Y₁) (X₀ : I → V₁) {e : I → G₂} {e₀ : G₂}
  (r : OrbitExpansion i Fₐ (fun k => f (pr (X₀ k))) e e₀)

include b ho hn hε ha ht hreg hr hZ hf r

/-- Comparison with the inverse transporter, on the two normalizing cosets. -/
theorem refinement (htame : ∀ k, TameRootCharacter (q.χ k))
    (hδ : δ ∈ lam₁.coset) (hη₀ : B₂.left e₀ η₀ ∈ lamZ.coset)
    (k : Σ a, SCOrbitIndex π₀ (X₀ a)) :
    m.groupFactor Q t Z p χ q h c lam₁ lamZ δ η₀ i ct (e k.1) (f (pr (X₀ k.1))) *
        (ω (j (scOrbitTransporter π₀ (X₀ k.1) k.2)) : ℂ) =
      q.relativeConstant Q t Z p m.ε i.j * (m.orbit q h p χ c).factor (f (scOrbitPoint π₀ pr X₀ k)) := by
  have he : (OrbitEmbedding.scalar Q Z q.factor (R.value (m.ε * m.g)) (q.regular m.regular)
      lam₁ lamZ (m.orbit q h p χ c) t δ (B₂.left e₀ η₀) : ℂ) = q.relativeConstant Q t Z p m.ε i.j := by
    have hs := q.lieOrbit_scalar Q t Z p χ m.ε i.j m.hexp m.continuous m.split m.bound ho hn hε
      m.nilpotent m.exponential m.regular h m.roots c m.barred (m.fields q h) (m.cover_regular c)
      m.splitting m.x m.y m.coord rfl ha ht lam₁ lamZ δ (B₂.left e₀ η₀) hreg b.restriction htame
    rw [lam₁.value_of_mem hδ, lamZ.value_of_mem hη₀, inv_one, one_mul, Units.val_one, mul_one] at hs
    exact hs
  rw [groupFactor, OrbitExpansion.refinement ct b _ _ _ lam₁ lamZ δ η₀ hr hZ f hf π₀ pr X₀ r k, he]

variable [TopologicalSpace U'] [CompactSpace Γ]
  {Λ A₁ Q₁ : Type*} [CommGroup Λ] [Group A₁] [Group Q₁] {φ : Monoid.End Q₁}

/-- Absolute comparison when the relative pinned product passes the
integral test and the root characters are trivial on units. -/
theorem normalized (hδ : δ ∈ lam₁.coset) (hη₀ : B₂.left e₀ η₀ ∈ lamZ.coset)
    (g₀ : J) (hpin : t.g = g₀ * i.incl p.g) (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (u : R.rootField i), ‖u‖ = 1 → q.χ i u = 1)
    (ha' : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (P₀ : PointReciprocity Q Λ) (hZ' : ∀ i ∈ P₀.inertia, Z.t i = 1)
    (I₀ : IntegralFrobenius Γ A₁ φ) (hl : LangSurjective φ) (f₀ : A₁ →* U)
    (hf₀ : Function.Injective f₀) (he : ∀ σ a, f₀ (I₀.act σ a) = C₀.act₀ σ (f₀ a))
    (hd : ∀ a, P₀.val (C₀.d (f₀ a)) = 1) (hlc : IsLocallyConstant t.v)
    (hint : ∀ σ, p.difference t χ i g₀ σ ∈ Set.range (t.sc.comp f₀))
    (hfixed : ∀ σ ∈ I₀.inertia, σ • g₀ = g₀)
    (hprod : ∀ σ ∈ I₀.inertia, t.sc (t.r σ) * t.n σ = i.incl ((p.r σ).val * p.n σ))
    (hv : P₀.val t.ν = 1) (k : Σ a, SCOrbitIndex π₀ (X₀ a)) :
    m.groupFactor Q t Z p χ q h c lam₁ lamZ δ η₀ i ct (e k.1) (f (pr (X₀ k.1))) *
        (ω (j (scOrbitTransporter π₀ (X₀ k.1) k.2)) : ℂ) =
      (m.orbit q h p χ c).factor (f (scOrbitPoint π₀ pr X₀ k)) := by
  have htame (a) : TameRootCharacter (q.χ a) := by
    let : IsUltrametricDist (R.rootField a) := IsUltrametricDist.subtype _
    intro z hz
    apply hu
    have h' : ‖z - 1‖ < ‖(1 : R.rootField a)‖ := by simpa using hz
    have h'' := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne
    rwa [max_eq_right h'.le, sub_add_cancel, norm_one] at h''
  have hone := q.relativeConstant_one Q t Z p χ m.ε i.j m.hexp m.continuous m.split m.bound
    ho hn hε hreg i rfl g₀ hpin hperiod hu ha' hb' P₀ hZ' I₀ hl f₀ hf₀ he hd hlc hint hfixed hprod hv
  rw [m.refinement Q t Z p χ q h c lam₁ lamZ δ η₀ i ct b ho hn hε ha ht hreg hr hZ f hf π₀ pr X₀ r
    htame hδ hη₀ k, hone, one_mul]

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
