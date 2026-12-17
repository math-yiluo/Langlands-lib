import Langlands.Endoscopy.Real.StandardClassical
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.WhittakerTwist
import Langlands.LocalFactor.ArchimedeanScaling
import Langlands.Representation.Archimedean.GeneralLinear
import Langlands.Analysis.OperatorTraceProof

/-! # Matching tests and the two trace forms in AMR (A.1) -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff InnerProductSpace
open MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean Langlands.RealReductive Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.Real.StandardClassical

open SimultaneousTransfer Parameter

universe u v w s i

abbrev LinearGroup (G : StandardClassical) := GeneralLinear G.degree ℝ

def theta (n : ℕ) := glTwist (1 : ℝ ≃ₐ[ℝ] ℝ) n (one_mul _)

/-- The upper triangular pinning and the positive Fourier character of AMR §5.2. -/
def genericCharacter : ∀ n : ℕ, GeneralLinear.upperUnipotent n ℝ →* ℂˣ
  | 0 => 1
  | n + 1 => Whittaker.standardCharacter LocalFactor.Archimedean.realStandardCharacter n

/-- In the even case the ambient coordinates are the two copies of `Half m`. -/
def Smooth (G : StandardClassical) (f : G.Points → ℂ) : Prop := by
  cases G with
  | bc b m =>
    exact ∃ F : GeneralLinear (SplitBC.size b (m + 1)) ℝ → ℂ,
      ContMDiff (matrixModel ℝ (SplitBC.size b (m + 1))) 𝓘(ℝ, ℂ) ∞ F ∧ ∀ g, f g = F g.val
  | evenSO m d =>
    exact ∃ F : Matrix.GeneralLinearGroup (EvenOrthogonal.Index m) ℝ → ℂ,
      ContMDiff 𝓘(ℝ, Matrix (EvenOrthogonal.Index m) (EvenOrthogonal.Index m) ℝ)
        𝓘(ℝ, ℂ) ∞ F ∧ ∀ g, f g = F (realFullGL m d g.val)

section TestModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Tests.{u,v}}

/-- A trivialized Haar line and the actual functions represented by the abstract tests. -/
structure TestModel (H : Type) [Group H] [TopologicalSpace H] (A : Tests.{u,v}) where
  evaluate : A.Test →ₗ[ℂ] (H → ℂ)
  injective : Function.Injective evaluate
  [meas : MeasurableSpace H]
  [borelSpace : BorelSpace H]
  haar : Measure (⊤ : Subgroup H)
  haar_ok : IsHaarMeasure haar
  coordinate : A.haar.Line
  unit : A.haar.coord coordinate = 1

/-- A raw orbital integral using the full centralizer, with quotient disintegration
for the same group Haar measure as in the trace. -/
def IsOrbital (M : TestModel H A) (θ : H ≃* H) (δ : H) (L : A.Test →ₗ[ℂ] ℂ) : Prop :=
  letI := M.meas
  letI := M.borelSpace
  let C := twistedCentralizer θ δ
  letI : MeasurableSpace (LeftQuotient C) := borel _
  letI : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  ∃ (μ : Measure C) (_ : IsHaarMeasure μ) (_ : IsMulRightInvariant μ)
    (ν : Measure (LeftQuotient C)),
    IsCompatible C (M.haar.map (fun x : (⊤ : Subgroup H) => x.val)) μ ν ∧
    ∀ f, Integrable (twistedOrbitFunction θ δ (M.evaluate f)) ν ∧
      L f = twistedOrbitalIntegral θ δ ν (M.evaluate f)

/-- A finite sum over rational orbits inside a supplied stable class. -/
def IsStableOrbital (M : TestModel H A) (γ : H) (L : A.Test →ₗ[ℂ] ℂ) : Prop :=
  ∃ (S : Finset H) (l : H → A.Test →ₗ[ℂ] ℂ), γ ∈ S ∧
    (∀ δ ∈ S, IsOrbital M (MulEquiv.refl H) δ (l δ)) ∧ L = ∑ δ ∈ S, l δ

/-- A representation with its trace-class integrated action on the given tests. -/
structure Integrated (M : TestModel H A) where
  rep : HilbertRepresentation.{0,w} H
  irreducible : rep.IsIrreducible
  unitary : rep.IsUnitary
  op : A.Test →ₗ[ℂ] (rep.Space →L[ℂ] rep.Space)
  traceClass : ∀ f, IsTraceClass (op f)
  integral : letI := M.meas
             letI := M.borelSpace
             ∀ f, HasIntegratedOperator rep.action ⊤ M.haar (M.evaluate f) (op f)

namespace Integrated

variable {M : TestModel H A} (P : Integrated.{u,v,w} M)

/-- Put the component operator on the right, as in AMR (5.8). -/
def traceWith (T : P.rep.Space →L[ℂ] P.rep.Space) : A.Test →ₗ[ℂ] ℂ where
  toFun f := operatorTrace ((P.op f).comp T)
  map_add' f g := by
    rw [map_add, ContinuousLinearMap.add_comp]
    exact operatorTrace_add _ _ (isTraceClass_precomp _ _ (P.traceClass f))
      (isTraceClass_precomp _ _ (P.traceClass g))
  map_smul' c f := by
    rw [map_smul, ContinuousLinearMap.smul_comp]
    exact operatorTrace_smul _ _ (isTraceClass_precomp _ _ (P.traceClass f))

omit [IsTopologicalGroup H] in
theorem traceWith_spec (T : P.rep.Space →L[ℂ] P.rep.Space) (f : A.Test) :
    letI := M.meas
    letI := M.borelSpace
    HasTwistedTraceOn P.rep.action ⊤ M.haar (M.evaluate f) T (P.traceWith T f) :=
  ⟨(P.op f).comp T, isTraceClass_precomp _ _ (P.traceClass f), rfl, fun x => P.integral f (T x)⟩

/-- The real groups on the packet side have compact center in the equal-rank cases. -/
def SquareIntegrable : Prop :=
  letI := M.meas
  ∀ x y : P.rep.Space,
    Integrable (fun g : (⊤ : Subgroup H) => ‖⟪P.rep.action g.val x, y⟫_ℂ‖ ^ 2) M.haar

end Integrated
end TestModel

/-- A nonvanishing factor on a related pair, apart from the common epsilon factor. -/
structure FactorTerms where
  newI : ℂˣ
  II : ℂˣ
  III : ℂˣ
  IV : ℝ
  positive : 0 < IV

/-- Artin normalization for *raw* orbital integrals (AGIKMS p. 212). -/
def FactorTerms.artin (ε : ℂˣ) (d : FactorTerms) : ℂ :=
  (ε : ℂ) * ((d.newI : ℂ) * (d.III : ℂ))⁻¹ * (d.II : ℂ) * d.IV

/-- Fixed geometric input for a standard datum. `none` means no matching pair. -/
structure Geometry (G : StandardClassical) where
  linear : Tests.{u,v}
  classical : Tests.{u,v}
  gl : TestModel G.LinearGroup linear
  group : TestModel G.Points classical
  gl_tests : ∀ f, (∃ t, gl.evaluate t = f) ↔
    ContMDiff (matrixModel ℝ G.degree) 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f
  group_tests : ∀ f, (∃ t, group.evaluate t = f) ↔ G.Smooth f ∧ HasCompactSupport f
  twistedPoint : linear.Index → G.LinearGroup
  stablePoint : classical.Index → G.Points
  twisted_orbital : ∀ j, IsOrbital gl (theta G.degree) (twistedPoint j) (linear.orbital j)
  stable_orbital : ∀ j, IsStableOrbital group (stablePoint j) (classical.orbital j)
  rows : Matching linear classical
  epsilon : ℂˣ
  terms : rows.regular → linear.Index → Option FactorTerms
  normalization : ∀ j k, rows.coeff j k = ((terms j k).map (FactorTerms.artin epsilon)).getD 0
  transfer : linear.Q →ₗ[ℂ] classical.Q
  matching : rows.IsTransfer transfer
  determines : rows.Determines
  flip : classical.Test →ₗ[ℂ] classical.Test
  flip_apply : ∀ t g, group.evaluate (flip t) g = group.evaluate t (G.outer (-1) g)
  flip_haar : letI := group.meas
              MeasurePreserving (fun g : (⊤ : Subgroup G.Points) =>
                (⟨G.outer (-1) g.val, Subgroup.mem_top _⟩ : (⊤ : Subgroup G.Points))) group.haar group.haar
  flip_kernel : ∀ t ∈ classical.kernel, flip t ∈ classical.kernel
  invariant : ∀ f t, classical.classOf t = transfer (linear.classOf f) →
    classical.classOf (flip t) = classical.classOf t

open Weil.Archimedean

variable {G : StandardClassical}

/-- The two independent LLC inputs. The classical relation is for ordered parameters. -/
structure Correspondence (G : StandardClassical) where
  member : G.Section → HilbertRepresentation.{0,w} G.Points → Prop
  linear : LClass .archimedean RealWeil G.degree →
    HilbertRepresentation.{0,s} G.LinearGroup → Prop

/-- Equivalence of the pullback of `π` along the indicated automorphism with `σ`. -/
def EquivalentAt (a : ℤˣ) (π σ : HilbertRepresentation.{0,w} G.Points) : Prop :=
  ∃ e : π.Space ≃L[ℂ] σ.Space, ∀ g x, e (π.action (G.outer a g) x) = σ.action g (e x)

variable {D : Geometry.{u,v} G} {φ : DiscreteParameter G} {C : Correspondence.{w,s} G}

/-- Sum for a single ordered packet. -/
def packetSum {ι : Type i} [Fintype ι] (π : ι → Integrated.{u,v,w} D.group) :
    D.classical.Test →ₗ[ℂ] ℂ := ∑ j, (π j).traceWith 1

/-- One ordered packet, including its transport to the conjugate parameter.
Stability is required before any comparison with GL. -/
structure Packet (C : Correspondence.{w,s} G) (φ : DiscreteParameter G) (D : Geometry.{u,v} G) where
  Index : Type i
  [finite : Fintype Index]
  [nonempty : Nonempty Index]
  π : Index → Integrated.{u,v,w} D.group
  discrete : ∀ j, (π j).SquareIntegrable
  distinct : ∀ j k, (π j).rep.IsEquivalent (π k).rep → j = k
  member : ∀ j, C.member φ.sectionMap (π j).rep
  complete : ∀ ψ a, Related φ.sectionMap ψ a → ∀ σ,
    C.member ψ σ ↔ ∃ j, EquivalentAt (G := G) a (π j).rep σ
  outer : ∀ j k, EquivalentAt (G := G) (-1) (π j).rep (π k).rep ↔ φ.Fixed ∧ j = k
  stable : D.classical.kernel ≤ LinearMap.ker (packetSum (D := D) π)

attribute [instance] Packet.finite Packet.nonempty

namespace Packet

variable (P : Packet C φ D)

def single := packetSum (D := D) P.π

/-- AMR's convention includes a second packet precisely in a two-element orbit. -/
def grouped : D.classical.Test →ₗ[ℂ] ℂ := by
  classical
  exact if φ.Fixed then P.single else P.single + P.single.comp D.flip

theorem grouped_stable : D.classical.kernel ≤ LinearMap.ker P.grouped := by
  intro t ht
  have h : P.single t = 0 := P.stable ht
  have h' : P.single (D.flip t) = 0 := P.stable (D.flip_kernel t ht)
  rw [LinearMap.mem_ker, grouped]
  split <;> simp [h, h']

def distribution : D.classical.Q →ₗ[ℂ] ℂ :=
  D.classical.kernel.liftQ P.grouped P.grouped_stable

theorem distribution_apply (t : D.classical.Test) :
    P.distribution (D.classical.classOf t) = P.grouped t := rfl

theorem transfer_fixed (h : φ.Fixed) (f : D.linear.Test) (t : D.classical.Test)
    (ht : D.classical.classOf t = D.transfer (D.linear.classOf f)) :
    P.distribution (D.transfer (D.linear.classOf f)) = P.single t := by
  rw [← ht, distribution_apply, grouped, ite_eq_left h]

theorem transfer_distinct (h : ¬ φ.Fixed) (f : D.linear.Test) (t : D.classical.Test)
    (ht : D.classical.classOf t = D.transfer (D.linear.classOf f)) :
    P.distribution (D.transfer (D.linear.classOf f)) = 2 * P.single t := by
  have hs : P.single (D.flip t) = P.single t :=
    congrArg (D.classical.kernel.liftQ P.single P.stable) (D.invariant f t ht)
  rw [← ht, distribution_apply, grouped, ite_eq_right h, LinearMap.add_apply,
    LinearMap.comp_apply, hs, two_mul]

end Packet

/-- GL LLC value and the Whittaker-normalized extension on this very representation. -/
structure LinearSide (C : Correspondence.{w,s} G) (φ : DiscreteParameter G)
    (D : Geometry.{u,v} G) where
  glRep : Integrated.{u,v,s} D.gl
  admissible : Langlands.Archimedean.IsAdmissible glRep.rep.action (unitaryCompact ℝ G.degree)
  parameter : C.linear (lClassOf φ.toGL) glRep.rep
  unique : ∀ σ, C.linear (lClassOf φ.toGL) σ → glRep.rep.IsEquivalent σ
  ℓ : Whittaker.functionals (GeneralLinear.upperUnipotent G.degree ℝ)
    (genericCharacter G.degree) (smoothRepresentation (matrixModel ℝ G.degree) glRep.rep.action)
  functional : IsWhittakerFunctional (matrixModel ℝ G.degree) glRep.rep.action
    (GeneralLinear.upperUnipotent G.degree ℝ) (genericCharacter G.degree) ℓ.val
  W : WhittakerTwist (theta G.degree)
    (smoothRepresentation (matrixModel ℝ G.degree) glRep.rep.action) ℓ
  T : glRep.rep.Space →L[ℂ] glRep.rep.Space
  smooth : ∀ v, T v.val = (W.op v).val
  intertwine : ∀ g v, T (glRep.rep.action g v) = glRep.rep.action (theta G.degree g) (T v)
  involutive : Function.Involutive T
  isometry : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ

/-- Twisted trace and stable pullback on all twisted tests. -/
def forms (P : Packet C φ D) (B : LinearSide C φ D) : LocalFormPair.{u} :=
  LocalFormPair.ofTransfer (B.glRep.traceWith B.T) P.distribution
    (D.transfer.comp D.linear.classOf)

/-- For fixed representations, evaluate the two fields on representatives of a match. -/
theorem forms_apply (P : Packet C φ D) (B : LinearSide C φ D)
    (f : D.linear.Test) (t : D.classical.Test)
    (ht : D.classical.classOf t = D.transfer (D.linear.classOf f)) :
    (forms P B).twisted f = operatorTrace ((B.glRep.op f).comp B.T) ∧
    (forms P B).stable f = P.grouped t := by
  refine ⟨rfl, ?_⟩
  change P.distribution (D.transfer (D.linear.classOf f)) = _
  rw [← ht, Packet.distribution_apply]

/-- Pullback of one ordered packet with no orbit multiplier. -/
def singlePullback (P : Packet C φ D) : D.linear.Test →ₗ[ℂ] ℂ :=
  (D.classical.kernel.liftQ P.single P.stable).comp (D.transfer.comp D.linear.classOf)

/-- Explicit conversion from one occurrence per outer orbit on invariant tests. -/
theorem stable_eq_singlePullback (P : Packet C φ D) (B : LinearSide C φ D) [Decidable φ.Fixed] :
    (forms P B).stable = (if φ.Fixed then (1 : ℂ) else 2) • singlePullback P := by
  change P.distribution.comp (D.transfer.comp D.linear.classOf) =
    (if φ.Fixed then (1 : ℂ) else 2) • singlePullback P
  apply LinearMap.ext
  intro f
  obtain ⟨t, ht⟩ := D.classical.kernel.mkQ_surjective (D.transfer (D.linear.classOf f))
  change D.classical.classOf t = _ at ht
  have e : singlePullback P f = P.single t := by
    change D.classical.kernel.liftQ P.single P.stable (D.transfer (D.linear.classOf f)) = _
    rw [← ht]
    rfl
  change P.distribution (D.transfer (D.linear.classOf f)) = _
  rw [LinearMap.smul_apply, e, smul_eq_mul]
  split
  · rename_i h
    rw [one_mul, P.transfer_fixed h f t ht]
  · rename_i h
    exact P.transfer_distinct h f t ht

end Langlands.Endoscopy.Real.StandardClassical
