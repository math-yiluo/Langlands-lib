import Langlands.Representation.Aubert.Twisted.ExchangedSupports
import Langlands.Representation.Induction.OpenSubgroupRestriction

/-! # The two component models of smooth parabolic induction -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted.IndexTwo
open Langlands.Induction

universe g u v w z
variable {G : Type g} [Group G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]

section Model
variable {H : Subgroup G} (D : IndexTwo H)
  {U : Type u} [AddCommGroup U] [Module ℂ U]
  {Z : Type z} [AddCommGroup Z] [Module ℂ Z]

/-- A model of the first support by an actual representation of the subgroup. -/
structure SupportModel (ρ : Representation ℂ G V) (σ : Representation ℂ H U) where
  proj : D.Support ρ
  inc : Representation.IntertwiningMap σ (ρ.comp H.subtype)
  res : Representation.IntertwiningMap (ρ.comp H.subtype) σ
  retract : ∀ x, res (inc x) = x
  composite : ∀ x, inc (res x) = proj.p x

namespace SupportModel
variable {D} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    {σ : Representation ℂ H U} {π : Representation ℂ H Z}
    (P : D.SupportModel ρ σ) (Q : D.SupportModel τ π)

/-- Write a map on the first support as a map on ambient spaces by zero extension. -/
def onSupport (a : σ.IntertwiningMap π) : D.SupportMap P.proj Q.proj where
  f := (Q.inc.comp (a.comp P.res)).toLinearMap
  comm h x := Representation.IntertwiningMap.isIntertwining _ _ (Q.inc.comp (a.comp P.res)) h x
  source x := by
    change Q.inc (a (P.res (P.proj.p x))) = Q.inc (a (P.res x))
    rw [← P.composite, P.retract]
  target x := by
    change Q.proj.p (Q.inc (a (P.res x))) = Q.inc (a (P.res x))
    rw [← Q.composite, Q.retract]

/-- A connected comparison on one support supplies a full-group comparison. -/
def compare (a : σ.Equiv π) : ρ.Equiv τ := by
  refine (P.onSupport Q a.toIntertwiningMap).equiv (Q.onSupport P a.symm.toIntertwiningMap) ?_ ?_
  · intro x
    change P.inc (a.symm (Q.res (Q.inc (a (P.res x))))) = P.proj.p x
    rw [Q.retract, Representation.Equiv.symm_apply_apply, P.composite]
  · intro x
    change Q.inc (a (P.res (P.inc (a.symm (Q.res x))))) = Q.proj.p x
    rw [P.retract, Representation.Equiv.apply_symm_apply, Q.composite]

theorem compare_inc (a : σ.Equiv π) (x : U) : P.compare Q a (P.inc x) = Q.inc (a x) := by
  have h := (P.onSupport Q a.toIntertwiningMap).extend_first (P.inc x)
  rw [← P.composite, P.retract] at h
  change P.compare Q a (P.inc x) = Q.inc (a (P.res (P.inc x))) at h
  rwa [P.retract] at h

theorem compare_other (a : σ.Equiv π) (x : U) :
    P.compare Q a (ρ D.ε (P.inc x)) = τ D.ε (Q.inc (a x)) := by
  rw [← P.compare_inc Q a]
  exact Representation.IntertwiningMap.isIntertwining _ _ (P.compare Q a).toIntertwiningMap _ _

/-- Commutativity of a diagram of full maps can be checked on the model. -/
theorem hom_ext {u v : ρ.IntertwiningMap τ} (h : ∀ x, u (P.inc x) = v (P.inc x)) : u = v := by
  apply SupportMap.ext_first P.proj
  intro x
  rw [← P.composite]
  exact h _

end SupportModel
end Model

section Induced
variable [TopologicalSpace G] [IsTopologicalGroup G] (K : OpenSubgroup G)
  (D : IndexTwo K.toSubgroup) (P : Subgroup G) (σ : Representation ℂ P V)

local notation "S" => SmoothFunctions (P.comap K.toSubgroup.subtype)
  (openSubgroupInducingRepresentation P K σ)
local notation "I" => smoothInduced (P.comap K.toSubgroup.subtype)
  (openSubgroupInducingRepresentation P K σ)

/-- Restriction to the identity component, as an intertwiner. -/
def restrictInduction : Representation.IntertwiningMap
    ((smoothInduced P σ).comp K.toSubgroup.subtype) I where
  toFun := openSubgroupInductionRestrict P K σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' _ := rfl

open Classical in
private def zeroValue (f : S) (x : G) : V :=
  if hx : x ∈ K then eval _ _ f ⟨x,hx⟩ else 0

omit [IsTopologicalGroup G] in
private theorem zero_mem (f : S) {x : G} (hx : x ∈ K) :
    zeroValue K P σ f x = eval _ _ f ⟨x,hx⟩ := dite_eq_left hx

omit [IsTopologicalGroup G] in
private theorem zero_out (f : S) {x : G} (hx : x ∉ K) :
    zeroValue K P σ f x = 0 := dite_eq_right hx

variable (hP : P ≤ K.toSubgroup)

/-- Extend the function on the identity component by zero. The image of its open
right stabilizer in the open subgroup is still open in the ambient group. -/
def zeroSection (f : S) : SmoothFunctions P σ := by
  let L := f.property.choose
  have hL := f.property.choose_spec
  let L' : OpenSubgroup G := ⟨L.toSubgroup.map K.toSubgroup.subtype,
    K.isOpen.isOpenMap_subtype_val _ L.isOpen⟩
  refine smoothFunctionOf P σ (zeroValue K P σ f) ?_ L' ?_
  · intro p x
    have hp : (p : G) ∈ K := hP p.property
    by_cases hx : x ∈ K
    · rw [zero_mem K P σ f (K.mul_mem hp hx), zero_mem K P σ f hx]
      exact f.1.property (⟨⟨p,hp⟩,p.property⟩ : P.comap K.toSubgroup.subtype) ⟨x,hx⟩
    · rw [zero_out K P σ f (mt (K.toSubgroup.mul_mem_cancel_left hp).mp hx),
        zero_out K P σ f hx, map_zero]
  · rintro ⟨_,k,hk,rfl⟩ x
    change zeroValue K P σ f (x * (k : G)) = zeroValue K P σ f x
    by_cases hx : x ∈ K
    · rw [zero_mem K P σ f (K.mul_mem hx k.property), zero_mem K P σ f hx]
      exact congrArg (fun y : EquivariantFunctions _ (openSubgroupInducingRepresentation P K σ) =>
        y.1 ⟨x,hx⟩) (hL ⟨k,hk⟩)
    · rw [zero_out K P σ f (mt (K.toSubgroup.mul_mem_cancel_right k.property).mp hx),
        zero_out K P σ f hx]

omit [IsTopologicalGroup G] in
private theorem ext {f g : SmoothFunctions P σ} (h : ∀ x, eval _ _ f x = eval _ _ g x) :
    f = g := Subtype.ext (Subtype.ext (funext h))

/-- The first inclusion as a map of subgroup representations. -/
def includeInduction : Representation.IntertwiningMap I
    ((smoothInduced P σ).comp K.toSubgroup.subtype) where
  toFun := zeroSection K P σ hP
  map_add' f g := by
    apply ext
    intro x
    change zeroValue K P σ (f + g) x = zeroValue K P σ f x + zeroValue K P σ g x
    by_cases hx : x ∈ K
    · rw [zero_mem K P σ _ hx, zero_mem K P σ _ hx, zero_mem K P σ _ hx]; rfl
    · rw [zero_out K P σ _ hx, zero_out K P σ _ hx, zero_out K P σ _ hx, add_zero]
  map_smul' c f := by
    apply ext
    intro x
    change zeroValue K P σ (c • f) x = c • zeroValue K P σ f x
    by_cases hx : x ∈ K
    · rw [zero_mem K P σ _ hx, zero_mem K P σ _ hx]; rfl
    · rw [zero_out K P σ _ hx, zero_out K P σ _ hx, smul_zero]
  isIntertwining' k := by
    apply LinearMap.ext
    intro f
    apply ext
    intro x
    change zeroValue K P σ ((I) k f) x = zeroValue K P σ f (x * k)
    by_cases hx : x ∈ K
    · rw [zero_mem K P σ _ hx, zero_mem K P σ _ (K.mul_mem hx k.property)]; rfl
    · rw [zero_out K P σ _ hx,
        zero_out K P σ _ (mt (K.toSubgroup.mul_mem_cancel_right k.property).mp hx)]

theorem restrict_include (f : S) :
    restrictInduction K P σ (includeInduction K P σ hP f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  exact zero_mem K P σ f k.property

/-- Smooth induction from a subgroup contained in the identity component. The
coefficient `σ` can already include the half-modulus twist of normalized induction. -/
def inducedModel : D.SupportModel (smoothInduced P σ) I where
  inc := includeInduction K P σ hP
  res := restrictInduction K P σ
  retract := restrict_include K P σ hP
  proj := {
    p := ((includeInduction K P σ hP).comp (restrictInduction K P σ)).toLinearMap
    comm h f := Representation.IntertwiningMap.isIntertwining _ _
      ((includeInduction K P σ hP).comp (restrictInduction K P σ)) h f
    idem f := by
      change includeInduction K P σ hP (restrictInduction K P σ (includeInduction K P σ hP
        (restrictInduction K P σ f))) = includeInduction K P σ hP (restrictInduction K P σ f)
      rw [restrict_include]
    total f := by
      apply ext
      intro x
      change zeroValue K P σ (restrictInduction K P σ f) x +
        zeroValue K P σ (restrictInduction K P σ (smoothInduced P σ D.ε f)) (x * D.ε) = eval _ _ f x
      by_cases hx : x ∈ K
      · rw [zero_mem K P σ _ hx, zero_out K P σ _ (D.mul_not_mem hx), add_zero]
        rfl
      · rw [zero_out K P σ _ hx, zero_mem K P σ _ (D.mul_mem_of_not_mem hx), zero_add]
        change eval P σ f (x * D.ε * D.ε) = eval P σ f x
        rw [D.mul_mul_self] }
  composite _ := rfl

theorem inducedModel_projection (f : SmoothFunctions P σ) (k : K) :
    eval P σ ((inducedModel K D P σ hP).proj.p f) k = eval P σ f k :=
  zero_mem K P σ (restrictInduction K P σ f) k.property

theorem inducedModel_projection_out (f : SmoothFunctions P σ) {g : G} (hg : g ∉ K) :
    eval P σ ((inducedModel K D P σ hP).proj.p f) g = 0 :=
  zero_out K P σ (restrictInduction K P σ f) hg

/-- The identity support is natural on coefficient maps. -/
theorem inducedModel_map (τ : Representation ℂ P W) (a : σ.IntertwiningMap τ)
    (f : SmoothFunctions P σ) :
    smoothInducedMap P a ((inducedModel K D P σ hP).proj.p f) =
      (inducedModel K D P τ hP).proj.p (smoothInducedMap P a f) := by
  apply ext
  intro x
  change a (eval P σ ((inducedModel K D P σ hP).proj.p f) x) = _
  by_cases hx : x ∈ K
  · exact (congrArg a (inducedModel_projection K D P σ hP f ⟨x,hx⟩)).trans
      (inducedModel_projection K D P τ hP (smoothInducedMap P a f) ⟨x,hx⟩).symm
  · rw [inducedModel_projection_out K D P σ hP f hx,
      inducedModel_projection_out K D P τ hP _ hx, map_zero]

omit [IsTopologicalGroup G] in
theorem factor_of_epsilon (hε : D.ε ∈ P) (g : G) : ∃ p : P, ∃ k : K, g = (p : G) * (k : G) := by
  by_cases hg : g ∈ K
  · exact ⟨1, ⟨g,hg⟩, (one_mul g).symm⟩
  · have hk : D.ε * g ∈ K := by
      have h := D.conj_mem (D.mul_mem_of_not_mem hg)
      rwa [← mul_assoc, D.mul_mul_self] at h
    exact ⟨⟨D.ε,hε⟩, ⟨D.ε * g,hk⟩, (D.mul_self_assoc g).symm⟩

/-- With the outside involution in the parabolic there is a single restriction
model. No condition on the reducibility of the restricted inducing module is needed. -/
def stableModel (hε : D.ε ∈ P) :
    Representation.Equiv ((smoothInduced P σ).comp K.toSubgroup.subtype) I :=
  openSubgroupInductionEquiv P K σ (factor_of_epsilon K D P hε)

/-- The outside action on the single model, with the actual inducing operator. -/
theorem stableModel_epsilon (hε : D.ε ∈ P) (f : SmoothFunctions P σ) (k : K) :
    eval _ _ (stableModel K D P σ hε (smoothInduced P σ D.ε f)) k =
      σ ⟨D.ε,hε⟩ (eval _ _ (stableModel K D P σ hε f) (D.conjugation k)) := by
  change eval P σ f ((k : G) * D.ε) = σ ⟨D.ε,hε⟩ (eval P σ f (D.ε * k * D.ε))
  have h := f.1.property (⟨D.ε,hε⟩ : P) (D.ε * k * D.ε)
  change eval P σ f (D.ε * (D.ε * k * D.ε)) = _ at h
  rwa [← mul_assoc D.ε (D.ε * (k : G)), D.mul_self_assoc] at h

end Induced
end Langlands.Aubert.Twisted.IndexTwo
