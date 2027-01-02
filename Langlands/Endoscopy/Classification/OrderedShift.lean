import Langlands.Endoscopy.Classification.AubertCompactCore
import Langlands.Endoscopy.Classification.LocalPrincipalFamilyProof
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceCover
import Langlands.Endoscopy.Classification.OrderedCoefficients
import Langlands.Endoscopy.Classification.OrderedTranslatedRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Central translation of measured Levi representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open GroupScheme SimultaneousTransfer MeasureTheory QuotientIntegration
open scoped PointInstances
universe b g r i j

namespace PrincipalCuts
open private unshift shift_unique shifted_centralizer from
  Langlands.Endoscopy.Classification.LocalPrincipalFamilyProof
variable {M : LocalGroup.{g}} {τ : MulAut M.X}

namespace Orbit

private theorem shift_exists (x : Orbit M τ) (a : Subgroup.center M.X) :
    ∃ y, Shift a x y := by
  obtain ⟨y,hy,hd,he⟩ := unshift a⁻¹ x
  refine ⟨y, ?_, hd.symm, he.symm⟩
  rw [hy, Subgroup.coe_inv, mul_inv_cancel_left]

/-- The central translate retaining the Haar measure on the whole
centralizer and the original quotient measure. -/
def translate (x : Orbit M τ) (a : Subgroup.center M.X) : Orbit M τ :=
  (shift_exists x a).choose

theorem shift_translate (x : Orbit M τ) (a : Subgroup.center M.X) :
    Shift a x (x.translate a) := (shift_exists x a).choose_spec

theorem translate_point (x : Orbit M τ) (a : Subgroup.center M.X) :
    (x.translate a).point = a.val * x.point := (x.shift_translate a).1

theorem translate_discriminant (x : Orbit M τ) (a : Subgroup.center M.X) :
    (x.translate a).discriminant = x.discriminant := (x.shift_translate a).2.1

theorem translate_unique {x y : Orbit M τ} {a : Subgroup.center M.X} (h : Shift a x y) :
    x.translate a = y := shift_unique (x.shift_translate a) h

private theorem compact_volume [SecondCountableTopology M.X] {A B : Subgroup M.X}
    (m₁ : OrbitMeasure M.haar A) (m₂ : OrbitMeasure M.haar B) (h : A = B) (e : HEq m₂ m₁)
    (D : Set M.X) : m₂.dh (Counting.compactPart B ∩ Subtype.val ⁻¹' D) =
      m₁.dh (Counting.compactPart A ∩ Subtype.val ⁻¹' D) := by
  subst B
  rw [eq_of_heq e]

/-- In particular take `D` to be the identity component when normalizing
on the connected part of a full centralizer. -/
theorem translate_compact_volume (x : Orbit M τ) (a : Subgroup.center M.X) (D : Set M.X) :
    (x.translate a).measure.dh (Counting.compactPart _ ∩ Subtype.val ⁻¹' D) =
      x.measure.dh (Counting.compactPart _ ∩ Subtype.val ⁻¹' D) := by
  let := x.second
  refine compact_volume (M := M) x.measure (x.translate a).measure ?_ (x.shift_translate a).2.2 D
  rw [translate_point, shifted_centralizer a]

end Orbit

theorem Descent.inChamber_of_translate {G : LocalGroup.{r}} {θ : MulAut G.X}
    (P : Descent G θ M τ) {a : Subgroup.center M.X} {x y : Orbit G θ} {t : Orbit M τ}
    {C : Set M.X} (hc : a.val * t.point ∈ C)
    (hxy : x.Corresponds (θ := θ) (τ := θ) (ContinuousMulEquiv.refl G.X) (fun _ => rfl) y)
    (he : P.Extends (t.translate a) y) : P.InChamber C a x t :=
  ⟨y, _, hxy, t.shift_translate a, he, by rw [Orbit.translate_point]; exact hc⟩

end PrincipalCuts

namespace PacketTable.Orbital.Datum
open PrincipalCuts LocalGroup LocalGroup.OrderedOrbits
attribute [local instance high] LocalGroup.conjugation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

theorem central_discriminant {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (α : G ≅ G)
    {z : rationalPoints G} (hz : z ∈ (center G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (n : ℕ) (p : rationalPoints G) :
    sqrtDiscriminant α (z^n * p) = sqrtDiscriminant α p := by
  unfold sqrtDiscriminant adjointDifferential
  rw [adjointAt_mul_of_mem_center α (((center G).carrier _).pow_mem hz n)]

variable {m : Datum F} {L P N : LocalGroup.{g}} {O : OrderedOrbits L P N}
    {c : m.S.CentralMeasures} {r : m.S.TorusMeasures} {C : O.Classes (m.localMatching c r)}
    {δ : m.N.rows m.E} {G U V : LocalGroup.{g}} {inc : G.X → L.X} {π : U.X → P.X} {ν : V.X → N.X}
    {S : Measured G inc (O.source (C.row δ))} {A : Measured U π (O.pos (C.row δ))}
    {B : Measured V ν (O.neg (C.row δ))}

/-- The source normalization and the joint product normalization persist
at every power, including a change to conjugate rational representatives. -/
theorem Discriminants.translated (hd : m.Discriminants C δ S A B)
    {z : rationalPoints m.X.G} {w : rationalPoints m.H}
    (h : CentralNorm (m.localMatching c r) z w) (n : ℕ)
    (a : Subgroup.center G.X) (b : Subgroup.center U.X) (d : Subgroup.center V.X) :
    (∀ i g, (((S.orbit i).translate (a^n)).discriminant : ℂ) =
      sqrtDiscriminant m.X.α ((rationalTwist m.X.α).conj g (z^n * (C.source δ i).val.val))) ∧
    ∀ j k g, (((A.orbit j).translate (b^n)).discriminant : ℂ) *
        ((B.orbit k).translate (d^n)).discriminant =
      sqrtDiscriminant (Iso.refl m.H) ((rationalTwist (Iso.refl m.H)).conj g
        (m.E.project (w^n * δ.val.val))) := by
  constructor
  · intro i g
    rw [Orbit.translate_discriminant, sqrtDiscriminant_conj, central_discriminant _ h.source]
    exact hd.1 i
  · intro j k g
    rw [Orbit.translate_discriminant, Orbit.translate_discriminant,
      sqrtDiscriminant_conj, map_mul, map_pow]
    exact (hd.2 j k).trans (central_discriminant (Iso.refl m.H) (z := m.E.project w)
      h.projected n (m.E.project δ.val.val)).symm

end PacketTable.Orbital.Datum
end Langlands.Endoscopy.Classification
