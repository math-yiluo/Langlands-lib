import Langlands.Endoscopy.Global.AuxiliaryDualChoices
import Langlands.Endoscopy.Global.RealizationTransport
import Langlands.Endoscopy.Global.AuxiliaryDualComparison

/-! # Conjugating individual torus embeddings in a common dual model -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
    (M N : DualModel F G L)
local notation "K" => AlgebraicClosure F

private theorem conjGroup_eq (u : L.dual) : L.group = MatrixLGroup.conjGroup u.val L.group :=
  (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer
    (show (u.val, (1 : Field.absoluteGaloisGroup F)) ∈ L.group from u.property))).symm

/-- Conjugate the embedding of each torus separately, keeping the matrix L-group. -/
def rechart (c : Choice F G → L.dual) : DualModel F G L where
  closed := M.closed
  section_exists := M.section_exists
  algebraic := M.algebraic
  reductive := M.reductive
  embed a := (MulAut.conj (c a).val).toMonoidHom.comp (M.embed a)
  isDual a := (M.conj (c a).val (conjGroup_eq (c a)) L.connected).isDual a
  compare a b e := by
    rw [M.compare]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨g, hg, h⟩
      refine ⟨_, L.dual.mul_mem (L.dual.mul_mem (c a).property hg)
        (L.dual.inv_mem (c b).property), fun x => ?_⟩
      rw [← h x]
      group
    · rintro ⟨g, hg, h⟩
      refine ⟨_, L.dual.mul_mem (L.dual.mul_mem (L.dual.inv_mem (c a).property) hg)
        (c b).property, fun x => ?_⟩
      calc
        _ = (c a).val⁻¹ * (g * ((c b).val * M.embed b x * (c b).val⁻¹) * g⁻¹) * (c a).val := by
          group
        _ = _ := by rw [h x]; group

/-- The new model displays a specified conjugate on an isomorphic presentation. -/
def Displays (a : Choice F G) (u : L.dual) : Prop :=
  ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (e : D ≅ a.cover), ∀ x : TorusDualPoints a,
    N.embed (withCover a e) x = u.val * M.embed a x * u.val⁻¹

theorem realize_list [NumberField F] (l : List (Choice F G × L.dual)) :
    ∃ c : Choice F G → L.dual, ∀ a u, (a, u) ∈ l → Displays M (rechart M c) a u :=
  prescribe M l

section Splittings

/-- Conjugate a splitting in the fixed matrix L-group. -/
def turn (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) (u : L.dual) :
    Field.absoluteGaloisGroup F →* ComplexGL L.n :=
  (MulAut.conj u.val).toMonoidHom.comp s

@[simp] theorem turn_one (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) :
    turn (L := L) s 1 = s := by
  ext σ : 1
  change (1 : ComplexGL L.n) * s σ * 1⁻¹ = s σ
  simp

theorem turn_mem (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
    (hs : ∀ σ, (s σ, σ) ∈ L.group) (u : L.dual) (σ : Field.absoluteGaloisGroup F) :
    (turn s u σ, σ) ∈ L.group := by
  rw [conjGroup_eq u]
  exact MatrixLGroup.conj_mem_conjGroup _ (hs σ)

private theorem turn_root {a : Choice F G} {j : TorusDualPoints a →* ComplexGL L.n}
    {x : a.lattice K} {r : ℂ → ComplexGL L.n} (u : L.dual) (h : IsDualRootHom L a j x r) :
    IsDualRootHom L a ((MulAut.conj u.val).toMonoidHom.comp j) x
      (fun c => u.val * r c * u.val⁻¹) := by
  obtain ⟨hi, hmul, hmem, hpoly, hact⟩ := h
  refine ⟨fun a b h => hi (by simpa using h), fun a b => ?_, fun c => ?_, fun i k => ?_,
    fun z c => ?_⟩
  · simp only [hmul]
    group
  · exact L.dual.mul_mem (L.dual.mul_mem u.property (hmem c)) (L.dual.inv_mem u.property)
  · obtain ⟨p, hp⟩ := polynomial_entries_mul u.val.val (u.val⁻¹).val (fun c => (r c).val) hpoly i k
    exact ⟨p, fun c => hp c⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hact z c]
    group

private theorem turn_root_iff (a : Choice F G) (j : TorusDualPoints a →* ComplexGL L.n)
    (x : a.lattice K) (u : L.dual) :
    IsDualRoot a L ((MulAut.conj u.val).toMonoidHom.comp j) x ↔ IsDualRoot a L j x := by
  have he : (L.conj u.val).dual = L.dual := by
    exact Subgroup.ext fun g => show (g, (1 : Field.absoluteGaloisGroup F)) ∈
      MatrixLGroup.conjGroup u.val L.group ↔ (g, (1 : Field.absoluteGaloisGroup F)) ∈ L.group by
        rw [← conjGroup_eq u]
  constructor
  · intro h
    apply IsDualRoot.of_conj u.val
    unfold IsDualRoot at *
    rw [he]
    exact h
  · intro h
    have h' := h.conj u.val
    unfold IsDualRoot at h'
    rw [he] at h'
    exact h'

/-- The pinning of a splitting needs just one prescribed torus embedding. -/
theorem splitting_coordinate (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
    (hs : IsSplittingSection M s) :
    ∃ a : Choice F G, ∀ (N : DualModel F G L) (u : L.dual), Displays M N a u →
      IsSplittingSection N (turn s u) := by
  obtain ⟨hc, hm, a, Δ, r, hΔ, hpos, hr, ha⟩ := hs
  refine ⟨a, fun N u h => ?_⟩
  obtain ⟨D, e, he⟩ := h
  let b := withCover a e
  have hb : N.embed b = (MulAut.conj u.val).toMonoidHom.comp (M.embed a) := MonoidHom.ext he
  refine ⟨(continuous_const.mul hc).mul continuous_const, turn_mem s hm u, b, Δ,
    fun x c => u.val * r x c * u.val⁻¹, hΔ, ?_, ?_, ?_⟩
  · intro x hx
    rw [hb] at hx
    exact hpos x ((turn_root_iff a (M.embed a) x u).mp hx)
  · intro x hx
    rw [hb]
    exact ⟨(turn_root_iff a (M.embed a) x u).mpr (hr x hx).1, turn_root u (hr x hx).2⟩
  · intro σ
    constructor
    · intro z
      rw [hb]
      change u.val * s σ * u.val⁻¹ * (u.val * M.embed a z * u.val⁻¹) *
        (u.val * s σ * u.val⁻¹)⁻¹ = u.val * M.embed a
          (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) * u.val⁻¹
      rw [← (ha σ).1 z]
      group
    · intro x hx
      refine ⟨((ha σ).2 x hx).1, fun c => ?_⟩
      change u.val * s σ * u.val⁻¹ * (u.val * r x c * u.val⁻¹) * (u.val * s σ * u.val⁻¹)⁻¹ =
        u.val * r (torusAction a σ x) c * u.val⁻¹
      rw [← ((ha σ).2 x hx).2 c]
      group

end Splittings

section Projection

open ZDual CanonicalExtension

variable [NumberField F] {S : Setting F}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {e : T.toGrp ⟶ G} {M}
    (P : CentralDualProjection S.projection.toMonoidHom M e)

private def centralHom : L.dual →* DualTorus F T :=
  MonoidHom.mk' (fun x => P.map (includeTarget S L x)) (by
    intro x y
    rw [map_mul, P.cocycle, show (includeTarget S L x).val.2 = 1 from rfl, dualAct_one_left])

/-- Conjugation by a point killed by the projection preserves normalization. -/
theorem turn_normalized (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
    (hs : IsSplittingSection M s)
    (hn : ∀ w (h : (s (S.projection w), w) ∈ (targetGroup S L).group), P.map ⟨_, h⟩ = 1)
    (u : L.dual) (hu : P.map (includeTarget S L u) = 1) :
    ∀ w (h : (turn s u (S.projection w), w) ∈ (targetGroup S L).group), P.map ⟨_, h⟩ = 1 := by
  intro w h
  let y : (targetGroup S L).group := ⟨(s (S.projection w), w), hs.2.1 _⟩
  have hy : P.map y = 1 := hn _ _
  have hui : P.map (includeTarget S L u⁻¹) = 1 := by
    change centralHom P u⁻¹ = 1
    erw [map_inv, show centralHom P u = 1 from hu, inv_one]
  have he : (⟨_, h⟩ : (targetGroup S L).group) = includeTarget S L u * y * includeTarget S L u⁻¹ := by
    apply Subtype.ext
    exact Prod.ext rfl (show w = 1 * w * 1 by simp)
  rw [he, P.cocycle, P.cocycle, hui, hy, hu, dualAct_one_right, dualAct_one_right]
  erw [one_mul, one_mul]

/-- A recharted model has the same central projection whenever a normalized
splitting is exhibited for its new embeddings. -/
def rechartProjection (c : Choice F G → L.dual)
    (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
    (hs : IsSplittingSection (rechart M c) s)
    (hn : ∀ w (h : (s (S.projection w), w) ∈ (targetGroup S L).group), P.map ⟨_, h⟩ = 1) :
    CentralDualProjection S.projection.toMonoidHom (rechart M c) e where
  map := P.map
  cocycle := P.cocycle
  continuous := P.continuous
  natural := ⟨s, hs, hn⟩
  torus a k hk x hx := by
    let y := torusPoint M a x
    change centralHom P (c a * y * (c a)⁻¹) = _
    erw [map_mul, map_mul, map_inv, mul_comm (centralHom P (c a)), mul_inv_cancel_right]
    exact P.torus a k hk x (includeTarget S L y).property

end Projection

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
