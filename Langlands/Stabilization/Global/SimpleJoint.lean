import Langlands.Stabilization.Global.SimpleSections
import Langlands.Stabilization.Global.SimpleTrace
import Langlands.Stabilization.Global.HeckeInfiniteTypes

/-! # Simple projection from geometric transfer and the Weyl actions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Archimedean CompactTransfer
open Langlands.CompactIwasawa

namespace Langlands.Stabilization.Global
universe u i w b z m j

namespace SimpleSpectrum
open HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G G' : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine G'.X.left]
  {D : HeckeData F G} {H : HeckeData F G'} {σ : Symmetries F G'} {R : Type}

/-- Change one infinite coordinate by the designated local automorphism. -/
def OuterStep (σ : Symmetries F G') (x y : InfiniteAdelicGroupPoints F G') : Prop :=
  ∃ v : InfinitePlace F,
    InfiniteAdelicGroupPoints.atPlace F G' v y = σ (.inl v) (InfiniteAdelicGroupPoints.atPlace F G' v x) ∧
    ∀ w : InfinitePlace F, w ≠ v →
      InfiniteAdelicGroupPoints.atPlace F G' w y = InfiniteAdelicGroupPoints.atPlace F G' w x

/-- Full orbital rows on smooth compactly supported tests, before imposing
finite compact types or local symmetries. -/
structure JointGeometry (D : HeckeData F G) (H : HeckeData F G') (σ : Symmetries F G')
    (O : OrbitalPair (D.infiniteTests (fun _ => .refl _)) (H.infiniteTests σ) R) where
  source : smoothCompact F G →ₗ[ℂ] (R → ℂ)
  stable : smoothCompact F G' →ₗ[ℂ] (R → ℂ)
  matching : LinearMap.range source ≤ LinearMap.range stable
  source_rows : ∀ x f, x.val = f.val → O.transfer x = source f
  stable_rows : ∀ y g, y.val = g.val → O.stable y = stable g

variable {O : OrbitalPair (D.infiniteTests (fun _ => .refl _)) (H.infiniteTests σ) R}
  (P : JointGeometry D H σ O)

/-- Quotient by the common kernel of the stable orbital rows. -/
def JointGeometry.target (h : IsMaximalCompact H.K)
    (ν : InfiniteAdelicGroupPoints F G' ≃ₜ* InfiniteAdelicGroupPoints F G') : Target.{0,0} :=
  { H.componentTests h ν with ker := LinearMap.ker P.stable }

variable (hd : IsMaximalCompact D.K) (hh : IsMaximalCompact H.K)
  (τ : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G)
  (ν : InfiniteAdelicGroupPoints F G' ≃ₜ* InfiniteAdelicGroupPoints F G')

/-- Weyl permutations on ordinary parameters and the normalized stable
character identities on matching pairs. -/
structure JointCharacters where
  U : Type
  M : TraceModel.{0,0,0,0,0,0,0,0,0,0,0} (D.componentTests hd τ) U
  A : Type
  V : Type
  [group : Group A]
  [action : MulAction A V]
  N : StableModel.{0,0,0,0,0,0,0,0,0,0,0,0,0} (P.target hh ν) A V
  J : Type
  idx : J → Index M
  rows : StableRows N (induced (combined M) idx)
  perm : M.W →* Equiv.Perm (combined M).Point
  weyl : ∀ w p f, flatten M (M.action w f) p.1 p.2 =
    flatten M f (perm w⁻¹ p).1 (perm w⁻¹ p).2
  preserves : ∀ w p, p.1 ∈ Set.range idx → (perm w p).1 ∈ Set.range idx
  covariance : ∀ w p q, perm w (point (combined M) idx p) = point (combined M) idx q →
    ∃ a : InfiniteAdelicGroupPoints F G' → InfiniteAdelicGroupPoints F G',
      (∀ x, Relation.ReflTransGen (OuterStep σ) x (a x)) ∧
      ∀ g h : smoothCompact F G', h.val = g.val ∘ a →
        rows.read ((P.target hh ν).ker.mkQ h) p.1 p.2 = rows.read ((P.target hh ν).ker.mkQ g) q.1 q.2
  spectral : ∀ f g, P.source f = P.stable g →
    ∀ k, rows.read ((P.target hh ν).ker.mkQ g) k = flatten M (M.Φ f) (idx k)

/-- The two twists are read from the global ones. The source and target
central subgroups are trivial as in the simple comparison. -/
def JointData (D : HeckeData F G) (H : HeckeData F G') (σ : Symmetries F G')
    (O : OrbitalPair (D.infiniteTests (fun _ => .refl _)) (H.infiniteTests σ) R) : Prop :=
  H.X = ⊥ ∧ ∃ (hd : IsMaximalCompact D.K) (hh : IsMaximalCompact H.K)
    (P : JointGeometry D H σ O),
    ∀ τ ν, (∀ x, τ (infinite F G x) = infinite F G (D.θ x)) →
      (∀ y, ν (infinite F G' y) = infinite F G' (H.θ y)) → Nonempty (JointCharacters P hd hh τ ν)

end SimpleSpectrum

/-- Analytic and geometric results used for simple projection. -/
structure SimpleJointLemmas : Prop extends SimpleGlobalLemmas.{i,w,b,z,m,j} where
  sections : SimpleSectionsStatement.{u,i,w,b,z,m,j}
  global : SimpleGlobalStatement.{u,i,w,b,z,m,j}
  identity : HeckeIdentityTestStatement
  classical : SimpleClassicalStatement.{0,b}
  split : SimpleSplitStatement.{0,b}
  orbit : SimpleOrbitStatement.{0,0}
  rational : SimpleRationalStatement.{0,0,b}
  types : HeckeInfiniteTypesStatement
  trace : SimpleTraceStatement

/-- Lift a prescribed simple member using geometric matching and normalized
characters at infinity and the classical descriptions at finite places. -/
def SimpleJointStatement : Prop :=
  SimpleJointLemmas.{u,i,w,b,z,m,j} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a),
    B.Admissible → B.SymmetricTransfer J.σ → IsConnectedReductive Z.G → Z.D.X = ⊥ →
    ∀ (e : J.simple) (Q : J.system.BlockRealization e.val (fun _ => .refl _)),
      SimpleSpectrum.JointData Z.D (B.Y e.val).D (J.σ e.val) Q.joint →
      (∀ p, Q.ClassicalAt.{i,w,b,z} p) →
      J.system.Lifts e.val ∧ Function.Surjective (J.system.member e.val) ∧
      J.system.LinearSection e.val ∧
      ∀ {C : ComponentTerms.{0,0}} (T : SpectralSide.{0,0,m,j} C)
        (b : T.Fam ≃ J.system.Fam) (c : C.H ≃ J.system.Test e.val),
        (∀ Y, c (T.member Y) = J.system.member e.val (b Y)) → T.Embeds

end Langlands.Stabilization.Global
