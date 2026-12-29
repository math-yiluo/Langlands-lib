import Langlands.Endoscopy.Real.ProductRealRotationLiftFibre
import Langlands.Representation.RealReductive.LefschetzTraceTransfer

/-! # Integrated coset traces for oriented discrete series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val) (a : ℤˣ)
  (f : TestFunction R 1)

private theorem trace_pair (ν : ℤˣ →* ℂˣ) :
    ∃ c, HasTwistedTraceOn X.out.val.action R.zeroGroup μ f.val (U.action (inr a)) c ∧
      HasTwistedTraceOn X.out.val.action R.zeroGroup μ f.val ((U.twist ν).action (inr a))
        ((ν a).val * c) := by
  have h := cosetTraceTwist U.action (U.twist ν).action (ν.comp rightHom)
    (ContinuousLinearEquiv.refl ℂ X.out.val.Space) (fun _ _ => rfl) R.zeroGroup μ f.val a
  simp only [MonoidHom.comp_apply,rightHom_inl,map_one,Units.val_one,one_mul,rightHom_inr,
    U.restrict,(U.twist ν).restrict] at h
  exact h ⟨_,(oriented_discreteTerm X).character.2.2 f.val f.property⟩

/-- The integrated trace on component `a`, with the component operator on the right. -/
def orientedTrace (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)
    (a : ℤˣ) (f : TestFunction R 1) : ℂ := (trace_pair X U a f 1).choose

theorem orientedTrace_spec :
    HasTwistedTraceOn X.out.val.action R.zeroGroup μ f.val (U.action (inr a))
      (orientedTrace X U a f) := (trace_pair X U a f 1).choose_spec.1

theorem orientedTrace_one : orientedTrace X U 1 f =
    ∫ g : R.zeroGroup, f.val (g : G) * classCharacter X g ∂μ := by
  apply (orientedTrace_spec X U 1 f).unique
  rw [map_one,map_one]
  exact (oriented_discreteTerm X).character.2.2 f.val f.property

theorem orientedTrace_twist (ν : ℤˣ →* ℂˣ) :
    orientedTrace X (U.twist ν) a f = (ν a).val * orientedTrace X U a f := by
  obtain ⟨c,hc,hν⟩ := trace_pair X U a f ν
  rw [(orientedTrace_spec X U a f).unique hc]
  exact (orientedTrace_spec X (U.twist ν) a f).unique hν

variable {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  (Y : FullSigns hn φ C) (ρ : ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X))
  (t : PairSigns m) {n : ℕ} {d : ℝˣ} (e : Chart d z) (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))

/-- Evaluate a label on the dual element and the associated trace on the inverse component. -/
def liftTerm (Y : FullSigns hn φ C) (z : PairSigns m) (X : F.OrientedClasses.{u,v,w} μ φ)
    (U : UnitaryLift α X.out.val)
    (ρ : ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X))
    (a : ℤˣ) (f : TestFunction R 1) (t : PairSigns m) : ℂ :=
  (ρ.val (Y.equiv (t,a))).val *
    orientedTrace X (U.twist (extensionEquiv Y z X ρ).component) a⁻¹ f

theorem liftTerm_packet : HasPacketTerm X.out.val (labelledLift Y z X U) R.zeroGroup μ f.val
    (Y.equiv (t,a)) (liftTerm Y z X U ρ a f t) := by
  refine ⟨ρ,_,_,labelledLift_packet Y X U ρ,?_,rfl⟩
  rw [Y.component]
  exact orientedTrace_spec X _ a⁻¹ f

theorem liftTerm_eq : liftTerm Y z X U ρ a f t =
    alternatingPairing e B ho X (supportComponent B ho (toRotationDual m t)) *
      orientedTrace X U a⁻¹ f := by
  rw [liftTerm,orientedTrace_twist,← mul_assoc,opposite_component e B ho]

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure] {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {j : Chart d z} (M : F.RotationModel hc ht hn j) (E : ComplexChart j)
  (ha : MarkingAction F hn z α)

include hP hind h hx hφ M E ha in
theorem packetTerm_iff (c : ℂ) :
    HasPacketTerm X.out.val (labelledLift Y z X U) R.zeroGroup μ f.val (Y.equiv (t,a)) c ↔
      c = alternatingPairing e B ho X (supportComponent B ho (toRotationDual m t)) *
        orientedTrace X U a⁻¹ f := by
  have hf := labelledLift_fibre Y X U hc ht hP hind h hx hφ M E ha
  obtain ⟨ρ₀⟩ := hf.1
  have hterm := liftTerm_packet X U a f Y ρ₀ t
  rw [← liftTerm_eq X U a f Y ρ₀ t e B ho]
  refine ⟨fun h' => ?_,fun h' => h'.symm ▸ hterm⟩
  exact (hf.2.2.2 R.zeroGroup μ f.val (Y.equiv (t,a))
    ⟨_,(oriented_discreteTerm X).character.2.2 f.val f.property⟩).unique h' hterm

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
