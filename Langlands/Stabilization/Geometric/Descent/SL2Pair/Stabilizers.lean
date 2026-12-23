import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelSlice
import Langlands.Stabilization.Geometric.Descent.JordanPart

/-! # Stabilizers of the two singular lifts -/

noncomputable section

open Langlands.Global Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "d₀" => modelDescendant hc h hr S
local notation "ι₀" => heightInclusion hc h hr S
local notation "Q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "x₀" => GlobalKGroup.rationalAt (globalGroup ℚ h hr) S () (c ℚ)
local notation "p₀" => RationalOrbit.heightPoint (quarterTurnOrbit h hr S hj hS)
local notation "u₀" => RationalOrbit.heightPoint (modelOrbit hc h hr S hj hS)

private theorem fixes_iff {A : Type} [Group A] (x g : A) :
    g ∈ twistedCentralizer (MonoidHom.id _) x ↔ MulAut.conj g x = x := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply,
    mul_inv_eq_iff_eq_mul]

private theorem fixes_iff_commute {A : Type} [Group A] (x g : A) :
    g ∈ twistedCentralizer (MonoidHom.id _) x ↔ Commute x g := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact eq_comm

include hc in
theorem model_subsingleton_components :
    Subsingleton (LocalRationalComponents (x₀)) :=
  subsingleton_localRationalComponents (TrivialQuotient.connected_at (G := G₀) (H := H₀)
    (i := ()) (j := ()) S (c ℚ) (shearEmbedding_represents (modelGlobalIso hc h hr) hc))

theorem heightInclusion_range : (ι₀).range =
    twistedCentralizer (MonoidHom.id _) (rotationLift h hr S) := by
  ext g
  rw [fixes_iff_commute]
  constructor
  · rintro ⟨y, rfl⟩
    exact heightInclusion_commute hc h hr S y
  · intro hg
    have hl : g.val ∈ localLifts (Q₀) (j := (G₀).indices S ()) (x₀) := by
      rw [mem_localLifts, TrivialQuotient.pointsAt]
      exact congrArg Subtype.val hg.eq
    let := model_subsingleton_components hc h hr S
    let k : (localLiftProjection (Q₀) (j := (G₀).indices S ()) (x₀)).ker :=
      ⟨⟨g.val, hl⟩, MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)⟩
    obtain ⟨y, hy⟩ := (d₀).pointsEquiv.surjective k
    refine ⟨⟨y, by rw [modelDomain]; exact Subgroup.mem_top _⟩, Subtype.ext ?_⟩
    exact congrArg (fun z => z.val.val) hy

private theorem fixes_semisimple {F : Type} [Field F] [CharZero F] {C : Component F}
    {x s : C.points} (hs : C.HasSemisimplePart x s) (g : C.points)
    (hx : MulAut.conj g x = x) : MulAut.conj g s = s := by
  have he := hs.conj g
  rw [hx] at he
  exact he.unique hs

theorem stabilizer_le_rotation : twistedCentralizer (MonoidHom.id _) (p₀) ≤
    twistedCentralizer (MonoidHom.id _) (rotationLift h hr S) := by
  intro g hg
  rw [fixes_iff] at hg
  apply (fixes_iff (rotationLift h hr S) g).mpr
  apply Subtype.ext
  funext v
  exact fixes_semisimple ((quarterTurnOrbit h hr S hj hS).atPlaces v) (g.val v)
    (congrArg (fun a => a.val v) hg)

theorem stabilizer_comap : (twistedCentralizer (MonoidHom.id _) (p₀)).comap (ι₀) =
    twistedCentralizer (MonoidHom.id _) (u₀) := by
  ext g
  refine (fixes_iff (p₀) ((ι₀) g)).trans (Iff.trans ?_ (fixes_iff (u₀) g).symm)
  have h₁ := modelSlice_conj hc h hr S hj g (u₀)
  have h₂ := modelSlice_shear hc h hr S hj hS
  have h₃ := h₁.trans (congrArg (MulAut.conj ((ι₀) g)) h₂)
  constructor
  · intro he
    exact modelSlice_injective hc h hr S hj (h₃.trans (he.trans h₂.symm))
  · intro he
    exact h₃.symm.trans ((congrArg (modelSlice hc h hr S hj).point he).trans h₂)

theorem stabilizer_map : (twistedCentralizer (MonoidHom.id _) (u₀)).map (ι₀) =
    twistedCentralizer (MonoidHom.id _) (p₀) := by
  rw [← stabilizer_comap, Subgroup.map_comap_eq_self]
  rw [heightInclusion_range]
  exact stabilizer_le_rotation h hr S hj hS

/-- Identification of the two subgroups used in the orbital quotient measures. -/
def stabilizerEquiv : twistedCentralizer (MonoidHom.id _) (u₀) ≃*
    twistedCentralizer (MonoidHom.id _) (p₀) :=
  (Subgroup.equivMapOfInjective _ (ι₀) (heightInclusion_injective hc h hr S)).trans
    (MulEquiv.subgroupCongr (stabilizer_map hc h hr S hj hS))

theorem stabilizerEquiv_apply (g : twistedCentralizer (MonoidHom.id _) (u₀)) :
    (stabilizerEquiv hc h hr S hj hS g).val = (ι₀) g.val := rfl

end Langlands.Stabilization.Geometric.Descent.SL2Pair
