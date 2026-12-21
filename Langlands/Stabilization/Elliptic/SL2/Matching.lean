import Langlands.Stabilization.Elliptic.SL2.Obstruction
import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.Orbital

/-! # The two matching equations on regular elliptic classes of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}

/-- Use a rational representative in the split group to evaluate the obstruction. -/
def splitDatum (r : StrongRepresentative F (group F)) : RegularDatum F (group F) where
  G₀ := group F
  a := r.a
  γ₀ := r.element
  ψ := { toFun := fun _ => MulEquiv.refl _, naturality := by intros; rfl }
  D := group F
  d := 𝟙 _

/-- A choice of rational representative at each nonsplit trace. -/
abbrev Representatives (I : TraceIndex p) :=
  ∀ t, {r : StrongRepresentative F (group F) // r.stable = I.cl t}

variable {I : TraceIndex p} (r : Representatives I)

/-- A family of obstruction characters computed in those coordinates. -/
abbrev Characters :=
  ∀ t, AdelicClasses F (group F) (I.cl t) → (kottwitzGroup (r t).val.a →* ℂˣ)

/-- Every character must come from the cohomological obstruction graph. -/
def IsObstructionFamily (χ : Characters r) : Prop :=
  ∀ t a, (splitDatum (r t).val).HasObstruction (relabel (r t).property.symm a) (χ t a)

/-- Matching for the identity datum and for every regular point on the
quadratic tori, with weights given by the character on the Kottwitz group. -/
def MatchesByObstruction (χ : Characters r) {dg : AdelicVolume F (group F)}
    (M : OrbitalData I dg) (f f₀ : AdelicGroupPoints F (group F) → ℂ)
    (h : TorusFunctions p) : Prop :=
  (∀ t, M.stable f₀ t = ∑' a, (χ t a 1 : ℂ) * M.value f t a) ∧
  ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
    let t := I.tr ⟨E, z⟩
    ∀ κ : kottwitzGroup (r t).val.a, κ ≠ 1 →
      torusValue h E z = ∑' a, (χ t a κ : ℂ) * M.value f t a

/-- In every rational coordinate system the unique obstruction weights
give exactly the determinant version of matching. -/
def MatchingStatement : Prop :=
  GlobalTorusTateNakayamaStatement →
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p),
    Nonempty (Representatives I) ∧
    ∀ r : Representatives I,
      (∀ t, (splitDatum (r t).val).IsRegularElliptic ∧
        ∃! κ : kottwitzGroup (r t).val.a, κ ≠ 1) ∧
      (∃! χ : Characters r, IsObstructionFamily r χ) ∧
      ∀ χ : Characters r, IsObstructionFamily r χ →
        (∀ (E : Quadratics F) (z : RegularPoints (p E).d),
          letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
          let t := I.tr ⟨E, z⟩
          ∀ (L : Labels z.val) (a : AdelicClasses F (group F) (I.cl t))
            (κ : kottwitzGroup (r t).val.a), κ ≠ 1 →
            (χ t a κ : ℂ) = sign (p E).d (L.adelic (I.atPoint E z a))) ∧
        ∀ (dg : AdelicVolume F (group F)) (M : OrbitalData I dg)
          (f f₀ : AdelicGroupPoints F (group F) → ℂ) (h : TorusFunctions p),
          MatchesByObstruction r χ M f f₀ h ↔
            (∀ t, M.stable f₀ t = M.stable f t) ∧ M.MatchesTori f h

end Langlands.Stabilization.Elliptic.SL2
