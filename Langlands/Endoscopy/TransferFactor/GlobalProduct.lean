import Langlands.Endoscopy.TransferFactor.AdelicIndependenceStatement
import Langlands.Endoscopy.TransferFactor.LocalComparison
import Langlands.Endoscopy.TransferFactor.TorusProductStatement

/-! # Global presentations of the terms in LS §6.4 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme Langlands.Global Langlands.ClassFieldTheory.Global

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

variable {F : Type} [Field F] [NumberField F]
    {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G₀) [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
    (E : TransferData F G₀ H W Wv) (i : Embeddings F)

/-- Root terms on the rational torus image expressed over a finite Galois
splitting field. Complex absolute values include the local degree. -/
def IsRootFamily {γH : Lie.AffinePoints H F} (c : TorusImage E γH)
    (second : Places F → ℂ) (fourth : Places F → ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
    (b : ∀ v, Above F L v)
    (a : splitCharacters F L c.a.T → Lˣ) (χ : splitCharacters F L c.a.T → Ideles L → ℂˣ)
    (χv : ∀ v, splitCharacters F L c.a.T → (Completion L (b v).place)ˣ → ℂˣ),
    let ρ := characterLattice.galoisRepresentation F L c.a.T
    let R := rootFinset L c.a.i
    let RH := rootFinsetFrom L c.a.i c.b.i c.f.hom
    let t := pointValues F L c.a.T c.image
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj c.a.T).toGrp ∧
    IsGaloisRootSet ρ R ∧ IsGaloisRootSet ρ RH ∧ RH ⊆ R ∧ IsRationalPoint ρ t ∧
    (∀ α ∈ R, rootValue t α ≠ 1) ∧ IsGlobalADatum ρ R a ∧ IsGlobalChiDatum ρ R χ ∧
    IsChiLocalization ρ b R χ χv ∧
    second = (fun v =>
      letI := (b v).base
      deltaII (localAction ρ (b v)) R RH (localA (b v) a) (χv v)
        (localPoint (b v) t)) ∧
    fourth = (fun v =>
      letI := (b v).base
      deltaIV (completionAbs F v) R RH (localPoint (b v) t) ^ placePower v)

/-- The four factors calculated from the rational torus image, and the class
of the adelic element on the simply connected preimage torus. -/
structure PairData (γH : Lie.AffinePoints H F) (δ : AdelicGroupPoints F G) where
  c : TorusImage E γH
  strong : c.Strong
  e : DualImage p E c
  dual : c.IsDual e
  κ : fixedDual (geometricAction F (p.choice c.a).scTorus)
  restrict : κ.val = scRestriction F (AlgebraicClosure F) (p.choice c.a) e.sT
  y : TorusAdeleH1 F (p.choice c.a).scTorus
  invariant : HasMuT p c.a c.image δ y
  first : Places F → ℂˣ
  second : Places F → ℂ
  two : Places F → ℂˣ
  fourth : Places F → ℝ
  splitting : IsDeltaIFamily (p.choice c.a) i κ first
  roots : IsRootFamily E c second fourth
  weil : ∃ P : WeilPairings.{u,0} c.a.T, IsDeltaTwoFamily P c.image two

variable {p E i} {γH γH' : Lie.AffinePoints H F} {δ δ' : AdelicGroupPoints F G}
    (a : PairData p E i γH δ) (b : PairData p E i γH' δ')

/-- `Δ_I Δ_II Δ_2 Δ_IV`, in the order used by `deltaQuasiSplitPart`. -/
def PairData.part (v : Places F) : ℂ :=
  (a.first v : ℂ) * a.second v * (a.two v : ℂ) * (a.fourth v : ℂ)

/-- Relative class, its dual lift and the localized cohomology data of
LS (6.3.1). The class on the first torus enters with exponent `-1`. -/
structure RelativeData where
  r : RelativeTorus p a.c.a b.c.a
  κ : fixedDual (geometricAction F r.U)
  left : PullsBack r.left κ a.κ
  right : PullsBack r.right κ b.κ
  x : ∀ v, PlaceH1 r.U v
  assembled : IsAssembled r.U i (r.mu a.y b.y) x
  z : Places F → ℂˣ
  pairing : ∀ v, PairsAt r.U i κ v (x v) (z v)

/-- The relative factor of §3.7, presented using the rational embeddings
and global data of §6.4. -/
def RelativeData.factor {a : PairData p E i γH δ} {b : PairData p E i γH' δ'}
    (m : RelativeData a b) (v : Places F) : ℂ :=
  a.part v / b.part v * (m.z v : ℂ)

variable (p E γH)

/-- Local factors normalized at a common rational reference pair. The values
at the reference have product one. Every comparison uses global data and
agrees at the finite places with simultaneous admissible local choices. -/
def IsNormalizedFamily (Δ : ∀ v, PlaceGroupPoints F G v → ℂ) : Prop :=
  ∃ (i : Embeddings F) (r : Reference p E) (base : Places F → ℂ),
    HasFiniteProduct base 1 ∧ ∀ δ, IsAdelicImage p E γH δ →
    ∃ (a : PairData p E i γH δ) (b : PairData p E i r.γH (diagonal F G r.γG))
      (m : RelativeData a b),
      (∀ w : FinitePlace F, IsFiniteComparison E i w γH δ r.γH r.γG
        (a.part (.inr w)) (b.part (.inr w)) (m.z (.inr w))) ∧
      ∀ v, Δ v (AdelicGroupPoints.atPlace F G v δ) = base v * m.factor v

end Langlands.Endoscopy.TransferFactor.Global
