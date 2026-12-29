import Langlands.Stabilization.Geometric.UnipotentProjectedColumns

/-! # Projection under changes of presentation compatible with tensors -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.StableLeviLabel

open GeometricRange Descent.BasisTransport
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V W : Finset (Place F)}

/-- A stable elliptic label at the enlarged level together with the
indexed product from which to recover its two factors. -/
structure Presentation (V W : Finset (Place F)) where
  G : GlobalKGroup F
  Z : GlobalCentralTorus G
  ζ : Z.Character
  T : GeometricTests ζ V
  D : DistributionBasis ζ V T
  C : CoefficientFamilies.{0,0,0,0} D
  Y : (⟨G,Z,ζ,V,T,D,C⟩ : CoefficientCase.{0,0,0,0} F).Enlargement W
  rows : Y.Coverage
  stable : Y.StableTensor
  quasi : G.toMultipleGroup.IsQuasiSplit
  d : {d : ↥Y.D.Δ // ζ.IsUnipotentPart W d.val.1}
  elliptic : d.val.val ∈ Y.C.Δell

namespace Presentation

variable (a b : Presentation V W)

def label : StableLeviLabel.{0,0,0,0} F W :=
  ⟨a.Y.atLevel,rfl,a.quasi,a.d.val,a.elliptic,a.Y.D.admissibleΔE_of_identity _ a.d.property⟩

def original : ↥a.D.Δ := (a.rows.projectStable a.stable a.d).1.val

def added : a.Y.I.Stable := (a.rows.projectStable a.stable a.d).2

def representative (f : a.T.space) : StableFactor F := ⟨⟨a.G,a.Z,a.ζ,V,a.T,a.D⟩,f,a.original⟩

theorem evaluate_tensor (f : a.T.space) (g : a.Y.P.tests) :
    a.label.evaluate (a.Y.P.tensor f g) = a.D.endoscopic a.original.val f * a.Y.I.stableOrbital a.added g :=
  a.rows.projectStable_eval a.stable a.d f g

/-- Only compatibility on pure tensors is needed. The added test map
is not required to be surjective or to match any distinguished test. -/
structure TensorChange where
  old : Descent.BasisTransport a.D b.D
  identity : ∀ p, a.ζ.IsUnipotentPart V p → b.ζ.IsUnipotentPart V (old.part p)
  extra : a.Y.P.tests → b.Y.P.tests
  tensor : ∀ f g, Compatible (a := a.label) (b := b.label) (a.Y.P.tensor f g)
    (b.Y.P.tensor (old.test f) (extra g))

namespace TensorChange

variable {a b} (P : a.TensorChange b)

theorem product (f : a.T.space) (g : a.Y.P.tests) :
    a.D.endoscopic a.original.val f * a.Y.I.stableOrbital a.added g =
    b.D.endoscopic b.original.val (P.old.test f) * b.Y.I.stableOrbital b.added (P.extra g) := by
  rw [← a.evaluate_tensor,← b.evaluate_tensor]
  exact (P.tensor f g).eval

/-- The projected index is transported without any scalar ambiguity. -/
theorem original_eq : P.old.stableIndex a.original = b.original := by
  obtain ⟨g,hg⟩ := a.stable.2 a.added
  let z := b.Y.I.stableOrbital b.added (P.extra g) / a.Y.I.stableOrbital a.added g
  have hi : b.ζ.IsUnipotentPart V (P.old.stableIndex a.original).val.1 :=
    P.identity _ (a.rows.projectStable a.stable a.d).1.property
  have hj : b.ζ.IsUnipotentPart V b.original.val.1 := (b.rows.projectStable b.stable b.d).1.property
  have e := DistributionBasis.compare_normalized (some b.original.val) (P.old.stableIndex a.original).val z
    (by rintro _ h; cases Option.some.inj h; exact hj.unique hi) (by
      intro t
      obtain ⟨f,rfl⟩ := P.old.test.surjective t
      simp only [image_eval,P.old.stableIndex_eval]
      unfold z
      rw [div_mul_eq_mul_div,div_eq_iff hg,mul_comm]
      exact (P.product f g).symm)
  exact Subtype.ext (Option.some.inj e.1).symm

theorem added_eq (g : a.Y.P.tests) :
    a.Y.I.stableOrbital a.added g = b.Y.I.stableOrbital b.added (P.extra g) := by
  obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne a.original.val
  have h := P.product f g
  rw [← P.original_eq,P.old.stableIndex_eval] at h
  exact mul_left_cancel₀ hf h

theorem compared {x y : OriginalFactor F} {f : a.T.space} {t : b.T.space}
    (hx : x.Represents (some (a.representative f))) (hy : y.Represents (some (b.representative t)))
    (ht : P.old.test f - t ∈ b.D.stablyNull) : x.Compared y := by
  apply OriginalFactor.Compared.change P.old a.original f t hx _ ht
  rw [P.original_eq]
  exact hy

end TensorChange
end Presentation
end Langlands.Stabilization.Geometric.StableLeviLabel
