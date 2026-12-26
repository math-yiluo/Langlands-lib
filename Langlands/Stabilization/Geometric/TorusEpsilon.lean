import Langlands.Stabilization.Geometric.TorusOrbitalValues
import Langlands.Stabilization.Geometric.OrbitalCoordinates

/-! # The torus epsilon map on the two-place space -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u w t r k

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {j : G.Index} (hj : IsTorus (G.component j).G) (hG : Subsingleton G.Index)
    (N : B.RegularNormalization)

namespace HeightDomainProducts

variable {I : V → Type*} {v : V} (P : HeightDomainProducts T I v)
    (loc : ζ.OrbitalClass V → ∀ i, I i)

/-- The product measure convention at ordinary classes of a torus.
For each class it suffices to normalize at one lift. -/
def TorusFactors : Prop :=
  ∀ c : ζ.OrbitalClass V, ∃ (x : Z.Domain V) (b : V → ℂˣ),
    ζ.orbitalOfTorus hj hG x.2 = c ∧ N.torusFactor hj hG x = ∏ i, b i ∧
    ∀ i (f : P.H i), (∀ h : i = v, h ▸ f ∈ P.C) →
      P.o i f (loc c i) = (b i : ℂ) * P.r i f x

theorem torus_compact (h : P.TorusFactors hj hG N loc) :
    P.CompactFactors loc (fun c => B.invariant (B.orbital c)) := by
  intro f hf c
  obtain ⟨x, b, rfl, he, hb⟩ := h c
  rw [N.invariant_torus hj hG x, he, Units.coe_prod]
  change _ * (∏ i, P.r i (f i) x) = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (hb i (f i) (by rintro rfl; exact hf)).symm

end HeightDomainProducts

namespace EpsilonData

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s : Finset V} {J : ∀ i, Submodule ℂ (H i)} (E : EpsilonData s J B.Γ)
    (C : ∀ i, Submodule ℂ (H i))

/-- Restrict the localization of the global arguments to ordinary orbits. -/
def onOrbits : EpsilonData s J (ζ.OrbitalClass V) where
  Γ := E.Γ
  loc c := E.loc (B.orbital c)
  a := E.a
  b := E.b

def torusLifts (P : ∀ v : s, HeightDomainProducts T E.Γ v.val)
    (h : ∀ v, (P v).TorusFactors hj hG N E.onOrbits.loc)
    (ordinary : ∀ (v : s) i, i ≠ v.val →
      OrbitalCoordinate.{w,t} (C i) ((P v).cusp i) (E.b i) ((P v).o i))
    (weighted : ∀ v : s,
      OrbitalCoordinate.{r,k} ((C v).comap (J v).subtype) ((P v).cusp v) (E.a v) ((P v).o v)) :
    E.onOrbits.LocalLifts C (fun v => (P v).tests) (fun c => B.invariant (B.orbital c)) :=
  E.onOrbits.localLiftsOfCoordinates C P _ (fun v =>
    (P v).torus_compact hj hG N _ (h v)) ordinary weighted

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H U} (D : ProductEvaluation p X)
    {Q : ↥s → TraceProducts ↥V T.space}
    (L : E.onOrbits.LocalLifts C Q (fun c => B.invariant (B.orbital c)))

include L

theorem torus_mem (f : twoPlaceZero p C Set.univ J) :
    ∃ g ∈ TraceProducts.cuspidal Q, g.val = N.torusReconstruct hj hG (E.localized D f) := by
  obtain ⟨g, hg, he⟩ := L.invariant D f f.property
  refine ⟨g, hg, ?_⟩
  funext x
  change g.val x = (N.torusFactor hj hG x : ℂ)⁻¹ *
    E.localized D f (B.orbital (ζ.orbitalOfTorus hj hG x.2))
  have h : B.invariant (B.orbital (ζ.orbitalOfTorus hj hG x.2)) g =
      E.localized D f (B.orbital (ζ.orbitalOfTorus hj hG x.2)) :=
    he (ζ.orbitalOfTorus hj hG x.2)
  rw [← h, N.invariant_torus hj hG x, inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- The linear map to the actual test space on the torus height domain. -/
def torusTest : twoPlaceZero p C Set.univ J →ₗ[ℂ] T.space :=
  ((N.torusReconstruct hj hG).comp ((E.localized D).domRestrict _)).codRestrict T.space
    fun f => by
      obtain ⟨g, _, he⟩ := E.torus_mem hj hG N C D L f
      exact he ▸ g.property

theorem torusTest_cuspidal (f : twoPlaceZero p C Set.univ J) :
    E.torusTest hj hG N C D L f ∈ TraceProducts.cuspidal Q := by
  obtain ⟨g, hg, he⟩ := E.torus_mem hj hG N C D L f
  have he' : g = E.torusTest hj hG N C D L f := Subtype.ext he
  exact he' ▸ hg

theorem torusTest_apply (f : twoPlaceZero p C Set.univ J) (c : ζ.OrbitalClass V) :
    B.invariant (B.orbital c) (E.torusTest hj hG N C D L f) =
      E.localized D f (B.orbital c) := by
  obtain ⟨_, l, y, _, hy, _⟩ := c.property
  let x : Z.Domain V := ⟨l, y⟩
  have hc : c = ζ.orbitalOfTorus hj hG x.2 := Subtype.ext hy
  rw [hc, N.invariant_torus hj hG x]
  change _ * ((N.torusFactor hj hG x : ℂ)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (Units.ne_zero _)]
  rfl

theorem torusTest_unique (f : twoPlaceZero p C Set.univ J) (g : T.space)
    (h : ∀ c, B.invariant (B.orbital c) g = E.localized D f (B.orbital c)) :
    g = E.torusTest hj hG N C D L f := by
  apply Subtype.ext
  funext x
  apply mul_left_cancel₀ (N.torusFactor hj hG x).ne_zero
  rw [← N.invariant_torus hj hG x, ← N.invariant_torus hj hG x, h, E.torusTest_apply]

theorem torusTest_product (f : ∀ i, H i) (hf : AtTwo C f) (ha : ∀ i, f i ∈ J i)
    (x : Z.Domain V) :
    let h : p f ∈ twoPlaceZero p C Set.univ J := by
      rw [D.twoPlaceZero_eq C J]
      exact product_mem ⟨hf, ha⟩
    (E.torusTest hj hG N C D L ⟨p f, h⟩).val x =
      (N.torusFactor hj hG x : ℂ)⁻¹ *
        epsilonFormula s J E.a E.b f (E.loc (B.orbital (ζ.orbitalOfTorus hj hG x.2))) := by
  exact congrArg ((N.torusFactor hj hG x : ℂ)⁻¹ * ·)
    (D.epsilonExtension_product s J E.a E.b f (E.allowed_of_mem ha) _)

end EpsilonData
end Langlands.Stabilization.Geometric
