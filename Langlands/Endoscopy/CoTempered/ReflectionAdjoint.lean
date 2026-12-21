import Langlands.Endoscopy.CoTempered.AdjointContinuation
import Langlands.Endoscopy.CoTempered.ArthurAdjoint

/-! # The adjoint law for the normalized maximal reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Filter _root_.Topology MeasureTheory GenericIntertwining MaximalReflection
open scoped ComplexConjugate TensorProduct

universe u g v x y

section Levi
variable {M : Type g} [Group M] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Product coordinates on the maximal Levi, its inducing module and its form.
The residual group has standard degree `n` in the degree decomposition `2*k + n = N`.
For unitary groups the coefficient ring can also be a split quadratic algebra. -/
structure LeviTensor (N : ℕ) (π : Representation ℂ M V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) where
  E : Type u
  [ring : CommRing E]
  [nontrivial : Nontrivial E]
  k : ℕ
  positive : 0 < k
  n : ℕ
  degree : 2 * k + n = N
  H : Type g
  [group : Group H]
  X : Type x
  [addX : AddCommGroup X]
  [modX : Module ℂ X]
  Y : Type y
  [addY : AddCommGroup Y]
  [modY : Module ℂ Y]
  split : M ≃* Matrix.GeneralLinearGroup (Fin k) E × H
  gl : Representation ℂ (Matrix.GeneralLinearGroup (Fin k) E) X
  classical : Representation ℂ H Y
  carrier : X ⊗[ℂ] Y ≃ₗ[ℂ] V
  equivariant : ∀ m x y, π m (carrier (x ⊗ₜ[ℂ] y)) =
    carrier (gl (split m).1 x ⊗ₜ[ℂ] classical (split m).2 y)
  bGL : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ
  bClassical : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ
  product : ∀ x y x' y', b (carrier (x ⊗ₜ[ℂ] y)) (carrier (x' ⊗ₜ[ℂ] y')) =
    bGL x x' * bClassical y y'

attribute [instance] LeviTensor.ring LeviTensor.nontrivial LeviTensor.group
  LeviTensor.addX LeviTensor.modX LeviTensor.addY LeviTensor.modY

variable {N : ℕ} {π : Representation ℂ M V} {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  (L : LeviTensor.{u,g,v,x,y} N π b)

/-- Unitarity of the general linear Arthur factor for the specified form. -/
def LeviTensor.UnitaryGL : Prop :=
  IsInner L.bGL ∧ ∀ m x x', L.bGL (L.gl m x) (L.gl m x') = L.bGL x x'

/-- The unitarity input for the residual packet member at strictly smaller degree. -/
def LeviTensor.UnitaryBelow : Prop :=
  L.n < N → IsInner L.bClassical ∧
    ∀ m y y', L.bClassical (L.classical m y) (L.classical m y') = L.bClassical y y'

end Levi

/-- The reverse normalized Weyl family on the transported line. The chamber of
integration and the domain of meromorphy are reflected by `s ↦ -conj s`. -/
structure ReverseNormalized {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}
    (K : Subgroup G) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    [MeasurableSpace (reverseDomain w)] (μ' : Measure (reverseDomain w)) (r' : ℂ → ℂ)
    (R' : ∀ s, (D.ind (w.act (π s))).IntertwiningMap (D.ind (π s))) (S A : Set ℂ) : Prop
    extends Continued K R' where
  integral : ∀ t ∈ (fun s : ℂ => -conj s) '' A,
    ∃ J' : (D.ind (w.act (π t))).IntertwiningMap (D.ind (π t)),
      ReverseIntegral w (π t) μ' J' ∧ ∀ g, R' t g = (r' t)⁻¹ • J' g
  meromorphicOn : ∀ g, Flat D K (fun s => w.act (π s)) g → ∀ x ω,
    ∀ s ∈ S, MeromorphicAt (coeff R' g x ω) (-conj s)

/-- Arthur (2.3.10) and the adjoint equality of Mok (3.3.8) in the maximal Weyl
model. The inverse lift acts on the transported line. Only the forward family
is multiplied by the comparison factor `e`. -/
def ReflectionAdjointStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G) [ν.IsHaarMeasure]
    (ls ε : G) (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    [MeasurableSpace D.M] [BorelSpace D.M] [MeasurableSpace D.N] [BorelSpace D.N]
    [MeasurableSpace (titsLift D ls ε hw).domain]
    [MeasurableSpace (reverseDomain (titsLift D ls ε hw))]
    (dm : Measure D.M) [dm.IsHaarMeasure] [SFinite dm] (dn : Measure D.N) [dn.IsHaarMeasure]
    (μ : Measure (titsLift D ls ε hw).domain) (μ' : Measure (reverseDomain (titsLift D ls ε hw)))
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (N : ℕ) (L : LeviTensor.{u,g,v,x,y} N (π 0) b)
    (r r' e : ℂ → ℂ) (S A : Set ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))))
    (R' : ∀ s, (D.ind ((titsLift D ls ε hw).act (π s))).IntertwiningMap (D.ind (π s))),
    Geometry K (titsLift D ls ε hw) dm dn μ μ' →
    IsLine π a → Continuous a → (∀ m m' : D.M, a (m * m') = a m + a m') →
    (∀ s, IsSmooth (π s)) → IsInner b → L.UnitaryGL → L.UnitaryBelow →
    (∀ (z : ℂ) (f₁ : D.sections (π z)), ∃ f, Flat D K π f ∧ f z = f₁) →
    (∀ (z : ℂ) (g₁ : D.sections ((titsLift D ls ε hw).act (π z))),
      ∃ g, Flat D K (fun s => (titsLift D ls ε hw).act (π s)) g ∧ g z = g₁) →
    Normalized K (titsLift D ls ε hw) π μ r R S A →
    ReverseNormalized K (titsLift D ls ε hw) π μ' r' R' S A →
    MeromorphicOn e S → AnalyticAt ℂ e 0 → e 0 ≠ 0 →
    AdjointScalars.{u,g} (titsLift D ls ε hw) r r' e A →
    (∀ᶠ s in imaginaryAxis,
      (∀ f, Flat D K π f → ∀ x ω, AnalyticAt ℂ (coeff R f x ω) s) ∧
      (∀ g, Flat D K (fun z => (titsLift D ls ε hw).act (π z)) g →
        ∀ x ω, AnalyticAt ℂ (coeff R' g x ω) s)) →
    ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K ν b _ (e s • R s f) g = pairing K ν b _ f (R' s g)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
