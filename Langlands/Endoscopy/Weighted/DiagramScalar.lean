import Langlands.Endoscopy.Weighted.DiagramRootProduct
import Langlands.Endoscopy.Weighted.OrbitComparison
import Langlands.Endoscopy.Weighted.UnramifiedPairing

/-! # Relative torus cycle in the descent scalar -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {Γ W U V U' V' J J' Y L M : Type*} [Group Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y]
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex Γ U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

  [TopologicalSpace Γ] {A₀ : Type*} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (j : KernelTorusMap A₀ C₀) (z : Cocycle Γ A₀) (hz : IsLocallyConstant z.val)

namespace PinnedTorus

/-- Multiply the pinned representative by the image of the cocycle in the
Lie factor. The sign is for a transporter acting on the left. -/
def relative : (Γ → U) × V := t.representative * j.push z

include hz in
theorem relative_cycle (h : C₀.regular (t.relative j z).1) : C₀.IsCycle (t.relative j z) := by
  have h₁ := t.cycle
  have h₂ := j.cycle z hz
  refine ⟨h, fun σ τ => ?_, fun σ => ?_⟩
  · simp only [relative, Prod.fst_mul, Pi.mul_apply, h₁.2.1, h₂.2.1, map_mul]
    ac_rfl
  · simp only [relative, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, h₁.2.2, h₂.2.2,
      mul_inv]
    ac_rfl

include hz in
theorem relative_lc (ht : IsLocallyConstant t.v) : IsLocallyConstant (t.relative j z).1 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 ht σ,
    (IsLocallyConstant.iff_eventually_eq _).1 hz σ] with τ h₁ h₂
  change t.v τ * j.incl (z.val τ) = t.v σ * j.incl (z.val σ)
  rw [h₁, h₂]

end PinnedTorus

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R) [CharZero K] (ε : rationalPoints S.toGrp)
  [IsAffineHom S.toGrp.X.hom]

/-- At regular reduction of the active linear roots, the explicit Lie
product is one. There is no exponential neighbourhood condition here. -/
theorem lieProduct_unit (X : Additive (lieKernel S.toGrp F))
    (hu : ∀ i (u : R.rootField i), ‖u‖ = 1 → q.χ i u = 1)
    (hb : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (hx : ∀ i, (q.factor i).active (R.value ε i) → ‖R.lieValue ε X i‖ = 1) :
    q.lieProduct ε X = 1 := by
  apply Finset.prod_eq_one
  intro i _
  unfold RootFactor.linear
  split
  · next h => exact hu i _ (by rw [norm_div, hx i h, hb, div_one])
  · rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]
  (hexp : TorusExponentialStatement.{0}) (hc : Continuous (algebraMap F K))
  (hs : IsSplitTorus (baseChanged F K S.toGrp)) (hb : WaldspurgerGroupBound F S.toGrp)
  (ho : 2 < residueChar F) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)
  {X : Additive (lieKernel S.toGrp F)} {g : rationalPoints S.toGrp}
  (hX : IsTopNilpotent S.toGrp X) (hg : IsLieExponential S.toGrp X g)
  (hr : DiagramGroupRegular C (R.point (ε * g)))

  {S₀ Y₀ : Type*} [Group S₀] [MulDistribMulAction Γ S₀] [MulAction Γ Y₀]
  [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀] {x : MulAction.fixedPoints Γ Y₀}
  {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
  {B₁ : TwistedSpace G₁ X₁} {B₂ : TwistedSpace G₂ X₂}
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B₂) (δ : X₁) (γ₀ : X₂)
  (d : LieOrbitFactor S₀ x A₀)
  (hreg : C₀.regular (t.relative j z).1)
  (hχ : j.character Q Z.cycle = d.χ)
  (hbase : (d.base : ℂ) = q.lieProduct ε X * (d.χ (lcClass z hz) : ℂ))

include hexp hc hs hb ho hn hε hX hg hr hreg hχ hbase

/-- Cancellation at a matching base point for the Lie factor with
linear root product and stabilizer invariant `z`. -/
theorem scalar_eq (ht : ∀ i, TameRootCharacter (q.χ i)) :
    (OrbitEmbedding.scalar Q Z q.factor (R.value (ε * g)) (q.regular hr) lam₁ lamZ d t δ γ₀ : ℂ) =
      (q.leading ε : ℂ) * typeThreeCorrection q.factor *
        (((lam₁.value δ)⁻¹ * lamZ.value γ₀ *
          (Q.pair (t.relative j z) Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  have he := j.inverse_pair_transport Q Z.cycle (t.relative_cycle j z hz hreg) t.cycle z hz rfl
  rw [OrbitEmbedding.scalar, Units.val_div_eq_div_val, div_eq_iff d.base.ne_zero, mwAbsoluteAt,
    q.absolute_eq ε hexp hc hs hb ho hn hε hX hg hr Q t Z ht, he, hχ, hbase]
  simp only [Units.val_mul]
  ac_rfl

variable [TopologicalSpace W] [TopologicalSpace U'] [CompactSpace Γ]
  {Λ A₁ Q₁ : Type*} [CommGroup Λ] [Group A₁] [Group Q₁] {φ : Monoid.End Q₁}

/-- Integral unramified normalization on the relative representative.
Neither the group pairing nor the Lie character need be separately trivial. -/
theorem scalar_one (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i (u : R.rootField i), ‖u‖ = 1 → q.χ i u = 1)
    (ha : ∀ i, ‖(q.a i : R.rootField i)‖ = 1) (hb' : ∀ i, ‖(q.b i : R.rootField i)‖ = 1)
    (hδ : δ ∈ lam₁.coset) (hγ : γ₀ ∈ lamZ.coset)
    (P₀ : PointReciprocity Q Λ) (hZ : ∀ i ∈ P₀.inertia, Z.t i = 1)
    (I : IntegralFrobenius Γ A₁ φ) (hl : LangSurjective φ) (f : A₁ →* U)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = C₀.act₀ σ (f a))
    (hd : ∀ a, P₀.val (C₀.d (f a)) = 1) (hlc : IsLocallyConstant t.v)
    (hint : ∀ σ, t.v σ * j.incl (z.val σ) ∈ Set.range f)
    (hi : ∀ i ∈ I.inertia, t.v i * j.incl (z.val i) = 1) (hv : P₀.val t.ν = 1) :
    OrbitEmbedding.scalar Q Z q.factor (R.value (ε * g)) (q.regular hr) lam₁ lamZ d t δ γ₀ = 1 := by
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  have ht (i) : TameRootCharacter (q.χ i) := by
    intro u h
    apply hu
    have h' : ‖u - 1‖ < ‖(1 : R.rootField i)‖ := by simpa using h
    have hn' := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne
    rwa [max_eq_right h'.le, sub_add_cancel, norm_one] at hn'
  have hp := P₀.integral (t.relative_cycle j z hz hreg) Z.cycle hZ I hl f hf he hd
    (t.relative_lc j z hz hlc) hint hi (by change P₀.val (t.ν * 1) = 1; rwa [mul_one])
  obtain ⟨hlead, hcorr⟩ := q.normalization ε hexp hc hs hb ho hn hε hperiod hu ha hb'
  apply Units.ext
  rw [q.scalar_eq Q t Z j z hz ε hexp hc hs hb ho hn hε hX hg hr lam₁ lamZ δ γ₀ d hreg hχ hbase ht,
    hlead, hcorr, lam₁.value_of_mem hδ, lamZ.value_of_mem hγ, hp]
  simp

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
