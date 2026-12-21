import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Stabilization.Geometric.DistributionBasis

/-!
# The index group of central translates and the translates of tests

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §2, p. 16. For a
rational central element `z` bounded outside `V` Arthur sets `f_z(x) = f(zx)`, and he lets `z`
range over `Z(G)^-_{V,o} = Z(G)_{V,o} Z_V / Z_V`. This file defines that group as the quotient of
`Z(G)_{V,o}` by the kernel of its action on `G_V / Z_V`, and the translates of tests. The
translate by a representative depends on the representative only through the value of `ζ_V` on
an element of `Z_V`. `GlobalCentre.TrivialOnTorusKernel` is the condition that these values are
`1`, and under it the translate by a class does not depend on the representative.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalCentralTorus.Character

variable {Z : GlobalCentralTorus G}

/-- At every place `v ∉ V` the local component `ζ_v` is trivial on every element of `Z(F_v)`
that lies in a compact subgroup. -/
def TrivialOnBoundedOutside (ζ : Z.Character) (V : Finset (Place F)) : Prop :=
  letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  ∀ v : Place F, v ∉ V → ∀ y : PlaceGroupPoints F Z.Z.toGrp v,
    (∃ K : Subgroup (PlaceGroupPoints F Z.Z.toGrp v),
      IsCompact (K : Set (PlaceGroupPoints F Z.Z.toGrp v)) ∧ y ∈ K) →
      ζ.atPlace v y = 1

end GlobalCentralTorus.Character

namespace GlobalCentre

variable (C : GlobalCentre G) (Z : GlobalCentralTorus G) (V : Finset (Place F))

/-- The elements of `Z(G)_{V,o}` that act on every component of `G_V` by an element of `Z_V`.
This is the kernel of the action of `Z(G)_{V,o}` on `G_V / Z_V`. -/
def torusKernel : Subgroup (C.boundedOutside V) where
  carrier := {z | ∀ j : G.Indices V, ∃ c : Z.Points V, C.atIndices V j z.val = Z.embedAt V j c}
  one_mem' j := ⟨1, by rw [OneMemClass.coe_one, map_one, map_one]⟩
  mul_mem' {a b} ha hb j := by
    obtain ⟨c, hc⟩ := ha j
    obtain ⟨d, hd⟩ := hb j
    exact ⟨c * d, by rw [Subgroup.coe_mul, map_mul, hc, hd, map_mul]⟩
  inv_mem' {a} ha j := by
    obtain ⟨c, hc⟩ := ha j
    exact ⟨c⁻¹, by rw [InvMemClass.coe_inv, map_inv, hc, map_inv]⟩

/-- Arthur's group `Z(G)^-_{V,o} = Z(G)_{V,o} Z_V / Z_V` (STF III, p. 16): the image of
`Z(G)_{V,o}` in the automorphisms of `G_V / Z_V`, as the quotient of `Z(G)_{V,o}` by the kernel
of its action. -/
abbrev BoundedQuotient := C.boundedOutside V ⧸ C.torusKernel Z V

/-- The image of a rational central element in a tuple of local components is central. -/
theorem commute_atIndices (j : G.Indices V) (z : rationalPoints C.Z.toGrp)
    (y : G.ComponentPoints V j) : Commute (C.atIndices V j z) y := by
  show C.atIndices V j z * y = y * C.atIndices V j z
  funext v
  exact ((C.localCentre v.val).commute_onPoints (j v) (C.rationalAt v.val z) (y v)).eq

/-- The condition that `ζ_V` takes the value `1` on every element of `Z_V` through which an element
of the kernel `C.torusKernel Z V` acts on a component of `G_V`. -/
def TrivialOnTorusKernel (ζ : Z.Character) : Prop :=
  ∀ w ∈ C.torusKernel Z V, ∀ (j : G.Indices V) (c : Z.Points V),
    C.atIndices V j w.val = Z.embedAt V j c → ζ.onPlaces V c = 1

variable {Z} {V}

/-- The translate `f ↦ f_z`, `f_z(x) = f(zx)`, on a test space stable under the translations by
`Z(G)_{V,o}`. -/
def translateTest {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (z : C.boundedOutside V) :
    T.space →ₗ[ℂ] T.space :=
  (C.translateLinear Z V z).restrict fun f hf => hT z f hf

@[simp]
theorem translateTest_apply {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (z : C.boundedOutside V) (f : T.space)
    (x : Z.Domain V) :
    (C.translateTest T hT z f).val x = f.val (C.translateDomain Z V z x) := rfl

/-- Translation by an element of the kernel multiplies a test by the value of `ζ_V⁻¹` at the
corresponding element of `Z_V`; under `TrivialOnTorusKernel` it fixes the test. -/
theorem translateTest_mul_of_mem {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (hζ : C.TrivialOnTorusKernel Z V ζ)
    (z : C.boundedOutside V) {w : C.boundedOutside V} (hw : w ∈ C.torusKernel Z V)
    (f : T.space) : C.translateTest T hT (z * w) f = C.translateTest T hT z f := by
  apply Subtype.ext
  funext x
  obtain ⟨j, y⟩ := x
  obtain ⟨c, hc⟩ := hw j
  rw [translateTest_apply, translateTest_apply, translateDomain_mul]
  have key : C.translateDomain Z V z (C.translateDomain Z V w ⟨j, y⟩) =
      ⟨j, (⟨Z.embedAt V j c, T.center_mem j c⟩ : Z.domain V j) *
        ⟨C.atIndices V j z.val * y.val, mul_mem (C.atIndices_mem_domain Z j z.2) y.2⟩⟩ := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    change C.atIndices V j z.val * (C.atIndices V j w.val * y.val) =
      Z.embedAt V j c * (C.atIndices V j z.val * y.val)
    rw [hc]
    exact (C.commute_atIndices V j z.val _).left_comm _
  rw [key, T.equivariant, hζ w hw j c hc, Units.val_one, inv_one, one_mul]
  rfl

/-- The translate by a representative of a class in `Z(G)^-_{V,o}` depends only on the class,
under `TrivialOnTorusKernel`. -/
theorem translateTest_eq_of_mk_eq {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (hζ : C.TrivialOnTorusKernel Z V ζ)
    {z z' : C.boundedOutside V}
    (h : (QuotientGroup.mk z : C.BoundedQuotient Z V) = QuotientGroup.mk z') (f : T.space) :
    C.translateTest T hT z f = C.translateTest T hT z' f := by
  have hw : z⁻¹ * z' ∈ C.torusKernel Z V := QuotientGroup.eq.mp h
  rw [← C.translateTest_mul_of_mem T hT hζ z hw f, mul_inv_cancel_left]

/-- The translate by the chosen representative of a class in `Z(G)^-_{V,o}`. -/
def classTranslate {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (z : C.BoundedQuotient Z V) :
    T.space →ₗ[ℂ] T.space :=
  C.translateTest T hT (Quotient.out z)

/-- Under `TrivialOnTorusKernel`, the translate by a class is the translate by any of its
representatives. -/
theorem classTranslate_mk {ζ : Z.Character} (T : GeometricTests ζ V)
    (hT : C.TranslationInvariant Z V T.space) (hζ : C.TrivialOnTorusKernel Z V ζ)
    (z : C.boundedOutside V) (f : T.space) :
    C.classTranslate T hT (QuotientGroup.mk z) f = C.translateTest T hT z f :=
  C.translateTest_eq_of_mk_eq T hT hζ (Quotient.out_eq _) f

end GlobalCentre

end Langlands.Stabilization.Geometric
