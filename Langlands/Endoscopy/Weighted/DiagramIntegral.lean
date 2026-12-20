import Langlands.Endoscopy.Weighted.IntegralPairing
import Langlands.Endoscopy.Weighted.DiagramRefinement

/-! # Frobenius integrality of the relative splitting on a matched torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open LocalGalois LocalGalois.Separable ValuativeRel
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {W U V U' V' J J' Y' L M : Type*} [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction (Gal(SeparableClosure F/F)) J] [MulAction (Gal(SeparableClosure F/F)) Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex (Gal(SeparableClosure F/F)) U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

variable {S₀ Y₀ A₀ : Type*} [Group S₀]
  [MulDistribMulAction (Gal(SeparableClosure F/F)) S₀] [MulAction (Gal(SeparableClosure F/F)) Y₀] [MulAction S₀ Y₀] [SMulDistribClass (Gal(SeparableClosure F/F)) S₀ Y₀]
  {x₀ : MulAction.fixedPoints (Gal(SeparableClosure F/F)) Y₀} [CommGroup A₀] [MulDistribMulAction (Gal(SeparableClosure F/F)) A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 (Gal(SeparableClosure F/F)) A₀ →* ℂˣ)

namespace LieSplitting
variable {L₀ : ℂˣ} (i : OrbitEmbedding (p.orbit χ L₀) t) (g₀ : J)
  (N : IntegralPointModel F C₀.act₀) (φ : Gal(SeparableClosure F/F))

/-- Geometric point of the model's generic fibre corresponding to the relative cocycle. -/
def integralCoordinate := N.coord.symm ((t.relative i.j p.inverse).1 φ)

theorem integralCoordinate_eq (hpin : t.g = g₀ * i.incl p.g) :
    t.sc (N.coord (p.integralCoordinate t χ i N φ)) = p.difference t χ i g₀ φ := by
  rw [integralCoordinate, N.coord.apply_symm_apply, p.relative_coord t χ i g₀ hpin]

/-- The pinned quotient is integral over the maximal unramified extension at every
Galois element if it agrees with the identity on inertia and is integral at Frobenius. -/
theorem difference_integral (hpin : t.g = g₀ * i.incl p.g)
    (hφ : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (hreg : C₀.regular (t.relative i.j p.inverse).1) (hlc : IsLocallyConstant t.v)
    (hfixed : ∀ σ ∈ separableInertia F, σ • g₀ = g₀)
    (hprod : ∀ σ ∈ separableInertia F,
      t.sc (t.r σ) * t.n σ = i.incl ((p.r σ).val * p.n σ))
    (hint : N.model.HasIntegralCoordinates (SeparableClosure F) (p.integralCoordinate t χ i N φ)) :
    ∀ σ, p.difference t χ i g₀ σ ∈ Set.range (t.sc.comp N.inclusion) := by
  have hi (σ) (hσ : σ ∈ separableInertia F) :=
    p.relative_eq_one t χ i g₀ hpin σ (hfixed σ hσ) (hprod σ hσ)
  intro σ
  obtain ⟨a, ha⟩ := N.range_of_frobenius φ hφ _ (t.relative_lc i.j p.inverse p.inverse_lc hlc)
    (t.relative_cycle i.j p.inverse p.inverse_lc hreg).2.1 hi hint σ
  exact ⟨a, (congrArg t.sc ha).trans (p.relative_coord t χ i g₀ hpin σ)⟩

end LieSplitting

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [IsAffineHom S.toGrp.X.hom]
  [CharZero F] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

namespace DiagramTorusMatch
open OrbitExpansion
variable (m : DiagramTorusMatch R) (q : DiagramTransferRoots R) (h : DiagramFolding C)
  (c : DiagramRootCover C)
  {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (η₀ : X₂)

variable (i : OrbitEmbedding (m.orbit q h p χ c) t) (ct : t.Conjugation)

variable [TopologicalSpace W]
  {Uₐ Vₐ Gbar I : Type*} [CommGroup Uₐ] [CommGroup Vₐ] [Group Gbar]
  {Cₐ : TorusComplex (Gal(SeparableClosure F/F)) Uₐ Vₐ} {πₐ : J →* Gbar} {Fₐ : TorusAbelianization Cₐ G₂ πₐ}
  {R₀ S₁ V₁ Y₁ : Type*} [Group R₀] [Group S₁] [MulAction R₀ V₁] [MulAction R₀ Y₁]
  {l : RationalLifts (Gal(SeparableClosure F/F)) S₀ R₀} {j : R₀ →* G₂}
  {Vᵣ Rbar : Type*} [CommGroup Vᵣ] [Group Rbar] [MulDistribMulAction (Gal(SeparableClosure F/F)) Rbar]
  {Cᵣ : TorusComplex (Gal(SeparableClosure F/F)) A₀ Vᵣ} {N : AbelianLift (m.orbit q h p χ c) l Cᵣ Rbar}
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

variable [TopologicalSpace U'] {Λ : Type*} [CommGroup Λ]

/-- Hyperspecial comparison for unramified root characters using the model at a
single arithmetic Frobenius lift and equality of the pinned products on inertia. -/
theorem normalized_of_frobenius (hδ : δ ∈ lam₁.coset) (hη₀ : B₂.left e₀ η₀ ∈ lamZ.coset)
    (g₀ : J) (hpin : t.g = g₀ * i.incl p.g) (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (u : R.rootField i), ‖u‖ = 1 → q.χ i u = 1)
    (ha' : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (P₀ : PointReciprocity Q Λ) (hZ' : ∀ i ∈ P₀.inertia, Z.t i = 1)
    (M₀ : IntegralPointModel F C₀.act₀) (φ : Gal(SeparableClosure F/F))
    (hφ : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (hd : ∀ a, P₀.val (C₀.d (M₀.inclusion a)) = 1) (hlc : IsLocallyConstant t.v)
    (hint : M₀.model.HasIntegralCoordinates (SeparableClosure F)
      (p.integralCoordinate t χ i M₀ φ))
    (hfixed : ∀ σ ∈ separableInertia F, σ • g₀ = g₀)
    (hprod : ∀ σ ∈ separableInertia F, t.sc (t.r σ) * t.n σ = i.incl ((p.r σ).val * p.n σ))
    (hv : P₀.val t.ν = 1) (k : Σ a, SCOrbitIndex π₀ (X₀ a)) :
    m.groupFactor Q t Z p χ q h c lam₁ lamZ δ η₀ i ct (e k.1) (f (pr (X₀ k.1))) *
        (ω (j (scOrbitTransporter π₀ (X₀ k.1) k.2)) : ℂ) =
      (m.orbit q h p χ c).factor (f (scOrbitPoint π₀ pr X₀ k)) := by
  exact m.normalized Q t Z p χ q h c lam₁ lamZ δ η₀ i ct b ho hn hε ha ht hreg hr hZ f hf
    π₀ pr X₀ r hδ hη₀ g₀ hpin hperiod hu ha' hb' P₀ hZ' (M₀.frobenius φ hφ) M₀.lang
    M₀.inclusion M₀.injective M₀.act_inclusion hd hlc
    (p.difference_integral t χ i g₀ M₀ φ hpin hφ hreg hlc hfixed hprod hint) hfixed hprod hv k

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
