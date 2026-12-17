import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.GLTwist
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.Whittaker.EntrywiseCharacter
import Langlands.Weil.Archimedean
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Langlands.Analysis.OperatorTraceProof

/-! # Real spectral transfer for a product of two simple twisted endoscopic factors -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.RealReductive Langlands.QuotientIntegration
open Langlands.Weil.Archimedean Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

namespace Langlands.Endoscopy.Real
open SimultaneousTransfer

universe u v p r i h

namespace Mezo

/-- The two real settings use the same pinned matrix formulas. -/
structure Coeff where
  E : Type
  [field : NormedField E]
  [algebra : NormedAlgebra ℝ E]
  [finite : FiniteDimensional ℝ E]
  σ : E ≃ₐ[ℝ] E
  square : σ * σ = 1

attribute [instance] Coeff.field Coeff.algebra Coeff.finite

def ordinary : Coeff where
  E := ℝ
  σ := 1
  square := one_mul _

def conjugateDual : Coeff where
  E := ℂ
  σ := Complex.conjAe
  square := by ext z; exact star_star z

abbrev Coeff.GL (C : Coeff) (n : ℕ) := GeneralLinear n C.E

def Coeff.θ (C : Coeff) (n : ℕ) := glTwist C.σ n C.square

/-- Whittaker data for the fixed upper pinning. -/
structure Additive where
  ψ : AddChar ℝ ℂ
  nontrivial : ψ ≠ 1
  continuous : Continuous ψ
  unitary : ∀ x, ‖ψ x‖ = 1

def Coeff.χ (C : Coeff) (n : ℕ) (a : Additive) :=
  Whittaker.entrywiseCharacter (a.ψ.compAddMonoidHom (Algebra.trace ℝ C.E).toAddMonoidHom) n

/-- A simple datum with its supplied discrete parameter domain and stable packet forms. -/
structure Factor where
  degree : ℕ
  positive : 0 < degree
  L : Type p
  [groupL : Group L]
  toWeil : L →* RealWeil
  discrete : Set (RealWeil →* L)
  tests : Tests.{u,v}
  stable : discrete → tests.Q →ₗ[ℂ] ℂ

attribute [instance] Factor.groupL

/-- Chosen representatives through the common endoscopic extension. The two
projections include the chosen identification with the product L-group over the Weil group. -/
structure Parameters (A B : Factor.{u,v,p}) where
  D : Type p
  [groupD : Group D]
  toWeil : D →* RealWeil
  φ : RealWeil →* D
  section_φ : toWeil.comp φ = MonoidHom.id _
  fst : D →* A.L
  snd : D →* B.L
  over₁ : A.toWeil.comp fst = toWeil
  over₂ : B.toWeil.comp snd = toWeil
  discrete₁ : fst.comp φ ∈ A.discrete
  discrete₂ : snd.comp φ ∈ B.discrete
  LH₁ : Type p
  LG : Type p
  LZ : Type p
  [groupH : Group LH₁]
  [groupG : Group LG]
  [groupZ : Group LZ]
  ξ₁ : D →* LH₁
  ξ : D →* LG
  project : LH₁ →* LZ
  auxWeil : LH₁ →* RealWeil
  glWeil : LG →* RealWeil
  centerWeil : LZ →* RealWeil
  overAux : auxWeil.comp ξ₁ = toWeil
  overGL : glWeil.comp ξ = toWeil
  overCenter : centerWeil.comp project = auxWeil
  admissibleTemperedH : Set (RealWeil →* LH₁)
  admissibleTemperedG : Set (RealWeil →* LG)
  aux_mem : ξ₁.comp φ ∈ admissibleTemperedH
  gl_mem : ξ.comp φ ∈ admissibleTemperedG

attribute [instance] Parameters.groupD Parameters.groupH Parameters.groupG Parameters.groupZ

variable {A B : Factor.{u,v,p}} (d : Parameters A B)

def Parameters.left := A.stable ⟨d.fst.comp d.φ, d.discrete₁⟩
def Parameters.right := B.stable ⟨d.snd.comp d.φ, d.discrete₂⟩

/-- The product on finite sums is constructed before any transfer is introduced. -/
def Parameters.tensor : A.tests.Q ⊗[ℂ] B.tests.Q →ₗ[ℂ] ℂ :=
  TensorProduct.lift (d.left.smulRight d.right)

@[simp] theorem Parameters.tensor_pure (x : A.tests.Q) (y : B.tests.Q) :
    d.tensor (x ⊗ₜ[ℂ] y) = d.left x * d.right y := rfl

/-- A target stable quotient with a dense image of finite sums of pure tests. -/
structure ProductTests (A B : Factor.{u,v,p}) where
  Y : Tests.{u,v}
  [top : TopologicalSpace Y.Q]
  includeTensor : A.tests.Q ⊗[ℂ] B.tests.Q →ₗ[ℂ] Y.Q
  dense : DenseRange includeTensor

attribute [instance] ProductTests.top

/-- Product property on the endoscopic side, with continuity for extension. -/
def ExtendsProduct (D : ProductTests A B) (S : D.Y.Q →ₗ[ℂ] ℂ) : Prop :=
  letI := D.top
  Continuous S ∧ S.comp D.includeTensor = d.tensor

/-- Measures in the left-quotient convention, with the Weil integral formula. -/
structure QuotientVolume {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (dg : Measure G) (J : Subgroup G) where
  [mul : MeasurableMul J]
  dj : Measure J
  haar : dj.IsHaarMeasure
  [right : dj.IsMulRightInvariant]
  [space : MeasurableSpace (LeftQuotient J)]
  [borelQ : BorelSpace (LeftQuotient J)]
  dq : Measure (LeftQuotient J)
  compatible : IsCompatible J dg dj dq

/-- A regular orbital coordinate with the measure on the full centralizer quotient. -/
structure Orbit {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (dg : Measure G) (θ : G ≃* G) where
  δ : G
  volume : QuotientVolume dg ((TwistedSpace.ofAut θ).centralizer δ)

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {dg : Measure G} {θ : G ≃* G} (o : Orbit dg θ) (f : G → ℂ)

def Orbit.converges : Prop :=
  letI := o.volume.space
  Integrable ((TwistedSpace.ofAut θ).orbitFunction o.δ f) o.volume.dq

def Orbit.value : ℂ :=
  letI := o.volume.space
  (TwistedSpace.ofAut θ).orbitalIntegral o.δ o.volume.dq f
end

/-- Available twisted tests in the chart `x ↦ xθ`. -/
structure Source (C : Coeff) (n : ℕ) where
  X : Tests.{u,v}
  test : X.Test →ₗ[ℂ] (C.GL n → ℂ)
  [space : MeasurableSpace (C.GL n)]
  [borelG : BorelSpace (C.GL n)]
  dg : Measure (C.GL n)
  haar : dg.IsHaarMeasure
  orbit : X.Index → Orbit dg (C.θ n)
  orbital : ∀ j f, (orbit j).converges (test f) ∧ X.orbital j f = (orbit j).value (test f)
  V : Type
  [norm : NormedAddCommGroup V]
  [scalar : NormedSpace ℝ V]
  [chart : ChartedSpace V (C.GL n)]
  [lie : LieGroup 𝓘(ℝ, V) ∞ (C.GL n)]
  smooth : ∀ f, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (test f)
  compact : ∀ f, HasCompactSupport (test f)

attribute [instance] Source.norm Source.scalar

/-- Full-group measure in the subgroup notation for Hilbert traces. -/
def Source.HasTrace {C : Coeff} {n : ℕ} (X : Source C n)
    (π : HilbertRepresentation.{0,r} (C.GL n)) (U : π.Space →L[ℂ] π.Space)
    (f : X.X.Test) (z : ℂ) : Prop :=
  letI := X.space
  letI := X.borelG
  HasTwistedTraceOn π.action ⊤ (X.dg.map (fun g => (⟨g, trivial⟩ : (⊤ : Subgroup (C.GL n)))))
    (X.test f) U z

/-- The normalized extension on a tempered member, on the original Hilbert space. -/
def Source.Normalized {C : Coeff} {n : ℕ} (X : Source C n) (a : Additive)
    (π : HilbertRepresentation.{0,r} (C.GL n)) (W : π.Space →L[ℂ] π.Space) : Prop :=
  letI := X.chart
  letI := X.lie
  (∀ g x, W (π.action g x) = π.action (C.θ n g) (W x)) ∧
  (∀ x, W (W x) = x) ∧ (∀ x, ‖W x‖ = ‖x‖) ∧
  ∃ ℓ : smoothVectors 𝓘(ℝ, X.V) π.action →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧
    IsWhittakerFunctional 𝓘(ℝ, X.V) π.action (GeneralLinear.upperUnipotent n C.E) (C.χ n a) ℓ ∧
    ∀ x, ∃ y, y.val = W x.val ∧ ℓ y = ℓ x

variable {d} {D : ProductTests A B} {C : Coeff}

/-- The auxiliary realization of the target of transfer. The stable orbital
coordinates sum over rational classes, with no additional discriminants. -/
structure Auxiliary (d : Parameters A B) (D : ProductTests A B) where
  H : Type h
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [topGroup : IsTopologicalGroup H]
  [space : MeasurableSpace H]
  [borelH : BorelSpace H]
  dh : Measure H
  haar : dh.IsHaarMeasure
  Z : Subgroup H
  central : Z ≤ Subgroup.center H
  volume : QuotientVolume dh Z
  reciprocity : (RealWeil →* d.LZ) → Z →* ℂˣ
  test : D.Y.Test →ₗ[ℂ] (H → ℂ)
  equivariant : ∀ f (z : Z) x, test f (z.val * x) =
    ((reciprocity (d.project.comp (d.ξ₁.comp d.φ)) z : ℂ)⁻¹) * test f x
  compact : ∀ f, IsCompact (closure (Induction.quotientMap Z '' Function.support (test f)))
  V : Type
  [norm : NormedAddCommGroup V]
  [scalar : NormedSpace ℝ V]
  [chart : ChartedSpace V H]
  [lie : LieGroup 𝓘(ℝ, V) ∞ H]
  smooth : ∀ f, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (test f)
  classes : D.Y.Index → ℕ
  orbit : ∀ j, Fin (classes j) → Orbit dh (MulEquiv.refl H)
  orbital : ∀ j f, (∀ k, (orbit j k).converges (test f)) ∧
    D.Y.orbital j f = ∑ k, (orbit j k).value (test f)
  packet : (RealWeil →* d.LH₁) → Type i
  [finite : Fintype (packet (d.ξ₁.comp d.φ))]
  member : packet (d.ξ₁.comp d.φ) → HilbertRepresentation.{h,r} H
  irreducible : ∀ k, (member k).IsIrreducible
  separated : ∀ j k, (member j).IsEquivalent (member k) → j = k
  centralAction : ∀ k (z : Z) v, (member k).action z.val v =
    (reciprocity (d.project.comp (d.ξ₁.comp d.φ)) z : ℂ) • v
  character : HilbertRepresentation.{h,r} H → H → ℂ
  centralCharacter : ∀ k (z : Z) x, character (member k) (z.val * x) =
    (reciprocity (d.project.comp (d.ξ₁.comp d.φ)) z : ℂ) * character (member k) x

attribute [instance] Auxiliary.groupH Auxiliary.topH Auxiliary.topGroup Auxiliary.space
  Auxiliary.borelH Auxiliary.finite

namespace Auxiliary
variable (H : Auxiliary d D)

/-- The inverse test character cancels the packet central character. -/
def integrand (f : D.Y.Test) : LeftQuotient H.Z → ℂ :=
  descend H.Z (fun x => H.test f x * ∑ k, H.character (H.member k) x) (by
    intro z x
    rw [H.equivariant]
    simp_rw [H.centralCharacter]
    rw [← Finset.mul_sum]
    generalize H.reciprocity (d.project.comp (d.ξ₁.comp d.φ)) z = c
    rw [mul_mul_mul_comm, inv_mul_cancel₀ c.ne_zero, one_mul])

def integral (f : D.Y.Test) : ℂ :=
  letI := H.volume.space
  ∫ q, H.integrand f q ∂H.volume.dq

/-- Descent and identification on the tensor subspace. The comparison scalar
includes any change from the product measure to the auxiliary quotient measure. -/
structure PacketComparison where
  q : D.Y.Q →ₗ[ℂ] ℂ
  scale : ℂˣ
  converges : ∀ f, letI := H.volume.space; Integrable (H.integrand f) H.volume.dq
  descends : ∀ f, q (D.Y.classOf f) = H.integral f
  continuous : letI := D.top; Continuous q
  pure : ∀ x y, q (D.includeTensor (x ⊗ₜ[ℂ] y)) = (scale : ℂ) * (d.left x * d.right y)

variable {H}

/-- Extend the two packet forms using the descended auxiliary integral. -/
def PacketComparison.product (J : H.PacketComparison) : D.Y.Q →ₗ[ℂ] ℂ :=
  (J.scale : ℂ)⁻¹ • J.q

end Auxiliary

/-- Pieces in the corrected Artin convention for a matching pair. -/
structure ArtinFactors where
  ε : ℂ
  newI : ℂ
  II : ℂ
  III : ℂ
  IV : ℂ

def ArtinFactors.value (b : ArtinFactors) : ℂ := b.ε * (b.newI * b.III)⁻¹ * b.II * b.IV

abbrev GLTests (C : Coeff) (A B : Factor.{u,v,p}) := Source.{u,v} C (A.degree + B.degree)

/-- Two geometric normalizations on common orbital coordinates. All changes
of orbital measures have already been incorporated in the rows. -/
structure Transfers (X : GLTests C A B) (D : ProductTests A B) (a : Additive) where
  regular : Set D.Y.Index
  norm : regular → X.X.Index → Prop
  factors : Additive → regular → X.X.Index → ArtinFactors
  artin : regular → X.X.Index →₀ ℂ
  mezo : regular → X.X.Index →₀ ℂ
  on_norm : ∀ j k, norm j k → artin j k = (factors a j k).value
  nonzero : ∀ j k, norm j k → artin j k ≠ 0
  vanishes : ∀ j k, ¬ norm j k → artin j k = 0
  ratio : ℂˣ
  convert : ∀ j, mezo j = (ratio : ℂ) • artin j
  T : X.X.Q →ₗ[ℂ] D.Y.Q
  M : X.X.Q →ₗ[ℂ] D.Y.Q
  artin_transfer : (Matching.mk (A := X.X) (B := D.Y) regular artin).IsTransfer T
  mezo_transfer : (Matching.mk (A := X.X) (B := D.Y) regular mezo).IsTransfer M
  determines : (Matching.mk (A := X.X) (B := D.Y) regular artin).Determines

variable {X : GLTests C A B} {a : Additive}

/-- A list of representatives for the ambient packet at the image parameter,
with spectral factors and the operators used in the twisted traces. -/
structure Spectrum (d : Parameters A B) (X : GLTests C A B) (I : Type i) where
  packet : (RealWeil →* d.LG) → Set (HilbertRepresentation.{0,r} (C.GL (A.degree + B.degree)))
  π : I → HilbertRepresentation.{0,r} (C.GL (A.degree + B.degree))
  irred : ∀ k, (π k).IsIrreducible
  unitary : ∀ k, (π k).IsUnitary
  covers : ∀ ρ, ρ ∈ packet (d.ξ.comp d.φ) ↔ ∃ k, (π k).IsEquivalent ρ
  separated : ∀ j k, (π j).IsEquivalent (π k) → j = k
  Δ : I → ℂ
  U : ∀ k, (π k).Space →L[ℂ] (π k).Space
  intertwines : ∀ k, Δ k ≠ 0 → U k ≠ 0 ∧
    ∀ g x, U k ((π k).action g x) = (π k).action (C.θ _ g) (U k x)
  trace : I → X.X.Test →ₗ[ℂ] ℂ
  computes : ∀ k f, X.HasTrace (π k) (U k) f (trace k f)

variable {I : Type i} {H : Auxiliary d D} {R : Transfers X D a} {F : Spectrum d X I}

/-- The spectral input in Mezo's direction on all representatives of the
geometrically transferred class, independently of the product rule. -/
def TemperedSum [Fintype I] (H : Auxiliary d D) (R : Transfers X D a) (F : Spectrum d X I) : Prop :=
  (∀ g, letI := H.volume.space; Integrable (H.integrand g) H.volume.dq) ∧
  ∀ f g, D.Y.classOf g = R.M (X.X.classOf f) →
    H.integral g = ∑ k, F.Δ k * F.trace k f

/-- Spectral isolation and comparison of intertwiners on one common model. -/
structure Isolated (F : Spectrum d X I) (a : Additive) where
  k : I
  off : ∀ j, j ≠ k → F.Δ j = 0
  W : (F.π k).Space →L[ℂ] (F.π k).Space
  normalized : X.Normalized a (F.π k) W
  scale : ℂˣ
  comparison : F.U k = (scale : ℂ) • W
  N : X.X.Test →ₗ[ℂ] ℂ
  computes : ∀ f, X.HasTrace (F.π k) W f (N f)

/-- Stable values are pulled back to *available* twisted tests. -/
def pair (R : Transfers X D a) (J : H.PacketComparison) (E : Isolated F a) : LocalFormPair.{u} :=
  LocalFormPair.ofTransfer E.N J.product (R.T.comp X.X.classOf)

/-- Either a normalized twisted trace is nonzero and the coefficient survives,
or a detectable finite tensor sum belongs to the Artin transfer image. -/
def Detects (R : Transfers X D a) (E : Isolated F a) : Prop :=
  (F.Δ E.k ≠ 0 ∧ ∃ f, E.N f ≠ 0) ∨
  ∃ t, D.includeTensor t ∈ LinearMap.range (R.T.comp X.X.classOf) ∧ d.tensor t ≠ 0

end Mezo
open Mezo

universe s t

/-- The extension and its uniqueness involve only the endoscopic side. -/
def MezoProductExtensionStatement : Prop :=
  ∀ {A B : Factor.{u,v,p}} {d : Parameters A B} {D : ProductTests A B}
    {H : Auxiliary.{u,v,p,s,t,h} d D} (J : H.PacketComparison),
    ExtendsProduct d D J.product ∧ ∀ S, ExtendsProduct d D S → S = J.product

/-- The reduction before the global argument. The row and operator conversions
are recorded separately, in the directions used in the spectral sum. -/
def MezoProductStatement : Prop :=
  ∀ {A B : Factor.{u,v,p}} {d : Parameters A B} {D : ProductTests A B}
    {C : Coeff} {X : GLTests C A B} {a : Additive} {I : Type i} [Fintype I]
    {H : Auxiliary.{u,v,p,s,t,h} d D} {F : Spectrum.{u,v,p,r,i} d X I}
    (R : Transfers X D a) (J : H.PacketComparison) (E : Isolated F a),
    TemperedSum H R F → Detects R E →
    let P := pair R J E
    R.M = (R.ratio : ℂ) • R.T ∧
    F.trace E.k = (E.scale : ℂ) • E.N ∧
    F.Δ E.k ≠ 0 ∧
    (∀ f, (∑ j, F.Δ j * F.trace j f) = (F.Δ E.k * (E.scale : ℂ)) * P.twisted f) ∧
    ∃ c : ℂ, c ≠ 0 ∧ c = (J.scale : ℂ) * (R.ratio : ℂ) / (F.Δ E.k * (E.scale : ℂ)) ∧
      P.twisted = c • P.stable ∧ P.HasNonzeroTest ∧
      ∀ b : ℂ, P.twisted = b • P.stable → b = c

/-- Identifying both distributions transports the witness and fixes the scalar. -/
def LocalScalarTransportStatement : Prop :=
  ∀ (P : LocalFormPair.{u}) (Q : LocalFormPair.{v}) (e : P.Test ≃ₗ[ℂ] Q.Test) (c : ℂ),
    Q.twisted.comp e.toLinearMap = P.twisted → Q.stable.comp e.toLinearMap = P.stable →
    P.HasNonzeroTest → P.twisted = c • P.stable →
    Q.HasNonzeroTest ∧ Q.twisted = c • Q.stable ∧ ∀ b : ℂ, Q.twisted = b • Q.stable → b = c

namespace Mezo
open Langlands.Analysis.OperatorIdeals

variable {A B : Factor.{u,v,p}} {d : Parameters A B} {D : ProductTests A B}
  {C : Coeff} {X : GLTests C A B} {a : Additive}

/-- A singleton ambient packet with a normalized trace. -/
structure SingletonData (d : Parameters A B) (X : GLTests C A B) (a : Additive) where
  π : HilbertRepresentation.{0,r} (C.GL (A.degree + B.degree))
  irred : π.IsIrreducible
  unitary : π.IsUnitary
  packet : (RealWeil →* d.LG) → Set (HilbertRepresentation.{0,r} (C.GL (A.degree + B.degree)))
  singleton : ∀ ρ, ρ ∈ packet (d.ξ.comp d.φ) ↔ π.IsEquivalent ρ
  W : π.Space →L[ℂ] π.Space
  nonzero : W ≠ 0
  normalized : X.Normalized a π W
  N : X.X.Test →ₗ[ℂ] ℂ
  computes : ∀ f, X.HasTrace π W f (N f)

namespace SingletonData
variable (S : SingletonData d X a)

/-- Use the operator `iW` with spectral coefficient `-1`. -/
def spectrum : Spectrum d X Unit where
  packet := S.packet
  π := fun _ => S.π
  irred := fun _ => S.irred
  unitary := fun _ => S.unitary
  covers := by simpa using S.singleton
  separated := fun _ _ _ => Subsingleton.elim _ _
  Δ := fun _ => -1
  U := fun _ => Complex.I • S.W
  intertwines := by
    intro _ _
    refine ⟨smul_ne_zero Complex.I_ne_zero S.nonzero, fun g x => ?_⟩
    simp only [smul_apply, S.normalized.1, map_smul]
  trace := fun _ => Complex.I • S.N
  computes := by
    intro _ f
    let := X.space
    let := X.borelG
    obtain ⟨T, hT, htr, hInt⟩ := S.computes f
    refine ⟨Complex.I • T, isTraceClass_smul _ T hT, ?_, fun x => ?_⟩
    · rw [operatorTrace_smul _ T hT, htr]
      rfl
    · simpa only [smul_apply, map_smul] using hInt (Complex.I • x)

def isolated : Isolated S.spectrum a where
  k := ()
  off := fun j hj => (hj (Subsingleton.elim j ())).elim
  W := S.W
  normalized := S.normalized
  scale := Units.mk0 Complex.I Complex.I_ne_zero
  comparison := rfl
  N := S.N
  computes := S.computes

/-- With identical geometric rows and no auxiliary measure correction, the
spectral side is `-i` times the normalized trace. The reverse scalar is `i`. -/
theorem scaled {H : Auxiliary d D} (R : Transfers X D a) (J : H.PacketComparison)
    (hr : R.ratio = 1) (hj : J.scale = 1)
    (hs : TemperedSum H R S.spectrum) (hn : ∃ f, S.N f ≠ 0) :
    let P := pair R J S.isolated
    P.twisted = Complex.I • P.stable ∧ P.HasNonzeroTest := by
  let P := pair R J S.isolated
  have he : P.twisted = Complex.I • P.stable := by
    apply LinearMap.ext
    intro f
    change S.N f = Complex.I * J.product (R.T (X.X.classOf f))
    have ht : R.T (X.X.classOf f) = R.M (X.X.classOf f) := by
      apply R.determines.eq_of_eval_eq
      intro j
      rw [R.artin_transfer f j, R.mezo_transfer f j]
      unfold Matching.row
      dsimp only
      rw [R.convert j, hr, Units.val_one, one_smul]
    obtain ⟨g, hg⟩ := D.Y.kernel.mkQ_surjective (R.M (X.X.classOf f))
    change D.Y.classOf g = R.M (X.X.classOf f) at hg
    rw [ht, ← hg, Auxiliary.PacketComparison.product, hj, Units.val_one, inv_one, one_smul,
      J.descends, hs.2 f g hg]
    rw [Fintype.sum_unique]
    change S.N f = Complex.I * (-1 * (Complex.I * S.N f))
    rw [neg_one_mul, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  refine ⟨he, ?_⟩
  change ∃ f : P.Test, P.twisted f ≠ 0 at hn
  obtain ⟨f, hf⟩ := hn
  refine ⟨f, fun hz => hf ?_⟩
  change P.stable f = 0 at hz
  rw [he, LinearMap.smul_apply, hz, smul_zero]

end SingletonData
end Mezo
end Langlands.Endoscopy.Real
