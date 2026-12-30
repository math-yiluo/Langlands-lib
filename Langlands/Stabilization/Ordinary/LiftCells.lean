import Langlands.Stabilization.Ordinary.LiftHeight
import Langlands.Stabilization.Geometric.UnipotentHeckePeriods
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Global.FiniteCompletionLocalField

/-! # Finite-place periods and equivariant cosets of an extended test -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary.RationalTest Set Filter Topology
open GeometricTests HeckePeriods
open scoped CategoryTheory.MonObj Classical ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Ordinary.RealizedTests.Lift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact OrbitalLift.place_locallyCompact partTopology

section Periods

variable {X Y T : Type} [Group X] [TopologicalSpace X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [Group T]

/-- Uniformity on a compact set of representatives gives uniformity everywhere,
using the inverse translation to handle the zero set. -/
theorem open_axis (r : Y →* X) (c : T →* X) (χ : T →* ℂˣ) (g : X → ℂ)
    (he : ∀ z x, g (c z * x) = (χ z : ℂ)⁻¹ * g x)
    (C : Set X) (hc : IsCompact C) (hs : ∀ x, g x ≠ 0 → ∃ z, c z * x ∈ C)
    (hl : ∀ x, ∀ᶠ p : X × Y in 𝓝 (x,1), g (p.1 * r p.2) = g p.1) :
    IsOpen ((periods g).comap r : Set Y) := by
  let N := {p : X × Y | g (p.1 * r p.2) = g p.1}
  have hsub : C ×ˢ ({1} : Set Y) ⊆ interior N := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 1 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (hl x)
  obtain ⟨U,V,_,hv,hu,h1,h⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior hsub
  have eq (k : Y) (hk : k ∈ V) (x : X) (hx : g x ≠ 0) : g (x * r k) = g x := by
    obtain ⟨z,hz⟩ := hs x hx
    have e : g (c z * x * r k) = g (c z * x) :=
      show (c z * x,k) ∈ N from interior_subset (h (show (c z * x,k) ∈ U ×ˢ V from ⟨hu hz,hk⟩))
    rw [mul_assoc,he,he] at e
    exact mul_left_cancel₀ (inv_ne_zero (Units.ne_zero _)) e
  apply ((periods g).comap r).isOpen_of_mem_nhds (g := 1)
  have hV := hv.mem_nhds (h1 (mem_singleton (1 : Y)))
  have hi : ∀ᶠ k : Y in 𝓝 1, k⁻¹ ∈ V := continuousAt_inv.preimage_mem_nhds (by simpa using hV)
  filter_upwards [hV,hi] with k hk hki
  intro x
  by_cases hx : g x = 0
  · by_cases hy : g (x * r k) = 0
    · exact hy.trans hx.symm
    · simpa only [map_inv,mul_inv_cancel_right] using (eq k⁻¹ hki _ hy).symm
  · exact eq k hk x hx

/-- Normalize a single slice at a nonzero value, and cut it down to a central coset. -/
theorem normalized_cell (e : T →* Y) (χ : T →* ℂˣ) (K : Subgroup Y)
    (ho : IsOpen (K : Set Y)) (hc : IsCompact (K : Set Y))
    (f : Y → ℂ) (he : ∀ z y, f (e z * y) = ((χ z)⁻¹ : ℂˣ).val * f y)
    (hp : ∀ y k, k ∈ K → f (y * k) = f y) (x : Y) (hx : f x ≠ 0) :
    ∃ u : Y → ℂ, (IsLocallyConstant u ∧
      (∀ z y, u (e z * y) = ((χ z)⁻¹ : ℂˣ).val * u y) ∧
      ∃ L, IsCompact L ∧ ∀ y, u y ≠ 0 → ∃ z, e z * y ∈ L) ∧
      (∀ k ∈ K, u (x * k) = 1) ∧ ∀ y, u y ≠ 0 → y ∈ cell e K x := by
  let U := cell e K x
  let u := U.indicator (fun y => f y / f x)
  have per (y k) (hk : k ∈ K) : u (y * k) = u y := by
    have h : y * k ∈ U ↔ y ∈ U := by
      constructor
      · rintro ⟨z,l,hl,heq⟩
        exact ⟨z,l * k⁻¹,K.mul_mem hl (K.inv_mem hk),by
          rw [← mul_assoc,← heq,← mul_assoc,mul_inv_cancel_right]⟩
      · rintro ⟨z,l,hl,heq⟩
        exact ⟨z,l * k,K.mul_mem hl hk,by rw [← mul_assoc,heq,mul_assoc]⟩
    by_cases hy : y ∈ U
    · simp only [u,indicator_of_mem (h.mpr hy),indicator_of_mem hy,hp y k hk]
    · simp only [u,indicator_of_notMem (mt h.mp hy),indicator_of_notMem hy]
  have sub (y) (hy : u y ≠ 0) : y ∈ U := by
    by_contra h
    exact hy (indicator_of_notMem h _)
  refine ⟨u,⟨?_,?_,(fun k => x * k) '' (K : Set Y),hc.image (continuous_const.mul continuous_id),?_⟩,?_,sub⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hm : y⁻¹ * y ∈ K := by simp
    filter_upwards [(ho.preimage (show Continuous (fun t : Y => y⁻¹ * t) from
      continuous_const.mul continuous_id)).mem_nhds (x := y) hm] with t ht
    simpa only [mul_inv_cancel_left] using per y (y⁻¹ * t) ht
  · intro z y
    have h : e z * y ∈ U ↔ y ∈ U := by
      constructor
      · rintro ⟨w,k,hk,hw⟩
        exact ⟨w * z,k,hk,by rw [map_mul,mul_assoc,hw]⟩
      · rintro ⟨w,k,hk,hw⟩
        exact ⟨w * z⁻¹,k,hk,by rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left,hw]⟩
    by_cases hy : y ∈ U
    · simp only [u,indicator_of_mem (h.mpr hy),indicator_of_mem hy,he,mul_div_assoc]
    · simp only [u,indicator_of_notMem (mt h.mp hy),indicator_of_notMem hy,mul_zero]
  · intro y hy
    obtain ⟨z,k,hk,hz⟩ := sub y hy
    exact ⟨z,k,hk,hz.symm⟩
  · intro k hk
    rw [per x k hk]
    exact (indicator_of_mem (self_mem e K x) _).trans (div_self hx)

end Periods

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {V : Finset (Place F)}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {j : G.Indices V}

abbrev Factor (j : G.Indices V) (v : V) := ((G.localGroup v.val).component (j v)).points

def axisAt (j : G.Indices V) (v : V) : Factor j v →* G.ComponentPoints V j :=
  ⟨⟨Pi.mulSingle v, Pi.mulSingle_one _⟩,Pi.mulSingle_mul v⟩

/-- Full-space transformation rule, attached to one tuple of labels. -/
def Central (ζ : Z.Character) (j : G.Indices V) (g : G.ComponentPoints V j → ℂ) : Prop :=
  ∀ z x, g (Z.embedAt V j z * x) = (ζ.onPlaces V z : ℂ)⁻¹ * g x

/-- An open product of subgroups, unrestricted at infinity, giving periods along
all of the finite axes. -/
structure Level (j : G.Indices V) (g : G.ComponentPoints V j → ℂ) where
  H : ∀ v, Subgroup (Factor j v)
  op : ∀ v, IsOpen (H v : Set (Factor j v))
  arch : ∀ w hw, H ⟨Sum.inl w, hw⟩ = ⊤
  compact : ∀ p hp, IsCompact (H ⟨Sum.inr p,hp⟩ : Set (Factor j ⟨Sum.inr p,hp⟩))
  period : ∀ p hp, H ⟨Sum.inr p,hp⟩ ≤ (periods g).comap (axisAt j ⟨Sum.inr p,hp⟩)

private theorem local_level {S : Split (Z.domain V j)} (b : S.Cut) {f : Z.Domain V → ℂ}
    (hf : SmoothOnDomain Z V f) (g : G.ComponentPoints V j → ℂ)
    (hg : g = b.extend (fun y => f ⟨j,y⟩)) (he : Central ζ j g)
    (C : Set (G.ComponentPoints V j)) (hc : IsCompact C)
    (hs : ∀ x, g x ≠ 0 → ∃ z, Z.embedAt V j z * x ∈ C)
    (p : FinitePlace F) (hv : Sum.inr p ∈ V) :
    let v : V := ⟨Sum.inr p,hv⟩
    ∃ H : Subgroup (Factor j v), IsOpen (H : Set (Factor j v)) ∧ IsCompact (H : Set (Factor j v)) ∧
      H ≤ (periods g).comap (axisAt j v) := by
  let v : V := ⟨Sum.inr p,hv⟩
  let : ValuativeRel (AtPlace F (.inr p)) := FiniteCompletion.valuativeRel p
  let : IsNonarchimedeanLocalField (AtPlace F (.inr p)) := FiniteCompletion.isNonarchimedeanLocalField p
  let : TotallyDisconnectedSpace (Factor j v) := component_disconnected (F := AtPlace F (.inr p)) _
  have basis := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (Factor j v)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2
  obtain ⟨L,hl,_⟩ := basis univ univ_mem
  let r := axisAt j v
  have hr : Continuous r := continuous_mulSingle v
  have hle : L.toSubgroup.map r ≤ Z.domain V j := S.compact_le _ (hl.image hr)
  have ho : IsOpen ((periods g).comap r : Set (Factor j v)) := by
    apply open_axis r (Z.embedAt V j) (ζ.onPlaces V) g he C hc hs
    intro x
    obtain ⟨I,hI,c,φ,hc',_,h⟩ := hf j (S.retract x)
    have h₁ : Continuous (fun t : G.ComponentPoints V j × Factor j v => S.retract t.1) :=
      S.continuous_retract.comp continuous_fst
    have h₂ : Continuous (fun t : G.ComponentPoints V j × Factor j v => S.retract (t.1 * r t.2)) :=
      S.continuous_retract.comp (continuous_fst.mul (hr.comp continuous_snd))
    have h₂' := h₂.continuousAt (x := (x,1))
    rw [ContinuousAt] at h₂'
    simp only [map_one,mul_one] at h₂'
    filter_upwards [(h₁.continuousAt (x := (x,1))).eventually h,h₂'.eventually h,
      (L.isOpen.preimage continuous_snd).mem_nhds (x := (x,1)) L.one_mem] with t ht hu hk
    let k : Z.domain V j := ⟨r t.2,hle ⟨t.2,hk,rfl⟩⟩
    have eq (i : I) : c i (S.retract (t.1 * r t.2)) = c i (S.retract t.1) := by
      obtain ⟨w,hw,a,n,ρ,s,l,hi⟩ := hc' i
      have hk' : S.retract (r t.2) = k := S.retract_coe k
      rw [map_mul S.retract,hk',hi,hi]
      have hne : (⟨Sum.inl w,hw⟩ : V) ≠ v := by simp [v]
      have htriv : k.val ⟨Sum.inl w,hw⟩ = 1 := Pi.mulSingle_eq_of_ne hne t.2
      simp only [Subgroup.coe_mul,Pi.mul_apply,htriv,mul_one]
    rw [hg]
    change b.b (S.h (t.1 * r t.2)).toAdd * f ⟨j,S.retract (t.1 * r t.2)⟩ =
      b.b (S.h t.1).toAdd * f ⟨j,S.retract t.1⟩
    rw [hu,ht,funext eq,map_mul S.h,(S.ker (r t.2)).mpr k.2,mul_one]
  obtain ⟨H,hcH,hH⟩ := basis _ (ho.mem_nhds ((periods g).comap r).one_mem)
  exact ⟨H.toSubgroup,H.isOpen,hcH,hH⟩

theorem hasLevel {S : Split (Z.domain V j)} (b : S.Cut) {f : Z.Domain V → ℂ}
    (hf : SmoothOnDomain Z V f) (g : G.ComponentPoints V j → ℂ)
    (hg : g = b.extend (fun y => f ⟨j,y⟩)) (he : Central ζ j g)
    (C : Set (G.ComponentPoints V j)) (hc : IsCompact C)
    (hs : ∀ x, g x ≠ 0 → ∃ z, Z.embedAt V j z * x ∈ C) : Nonempty (Level j g) := by
  choose H ho hk hp using local_level b hf g hg he C hc hs
  let B : ∀ v, Subgroup (Factor j v)
    | ⟨.inl _,_⟩ => ⊤
    | ⟨.inr p,h⟩ => H p h
  refine ⟨B,?_,fun _ _ => rfl,hk,hp⟩
  rintro ⟨w|p,h⟩
  · exact isOpen_univ
  · exact ho p h

variable {g : G.ComponentPoints V j → ℂ}

/-- The finite right periods can be used at every finite coordinate at once. -/
theorem Level.right (L : Level j g) (x y : G.ComponentPoints V j)
    (ha : ∀ w hw, x ⟨Sum.inl w,hw⟩ = y ⟨Sum.inl w,hw⟩)
    (hf : ∀ p hp, (x ⟨Sum.inr p,hp⟩)⁻¹ * y ⟨Sum.inr p,hp⟩ ∈ L.H ⟨Sum.inr p,hp⟩) :
    g y = g x := by
  have hk : x⁻¹ * y ∈ periods g := by
    apply axis_product (periods g) L.H
    rintro ⟨w|p,h⟩
    · rw [Pi.mul_apply,Pi.inv_apply,ha w h,inv_mul_cancel]
      exact Subgroup.one_mem _
    · exact ⟨hf p h,L.period p h (hf p h)⟩
  simpa only [mul_inv_cancel_left] using (show g (x * (x⁻¹ * y)) = g x from hk x)

open Langlands.GroupScheme

theorem Central.axis (he : Central ζ j g) (v : V) (z : Z.LocalPoints v.val)
    (y : G.ComponentPoints V j) :
    g (axisAt j v (rationalPoints.map ((Z.localTorus v.val).embed (j v)) z) * y) =
      ((ζ.localCharacter v.val z)⁻¹ : ℂˣ).val * g y := by
  let u : Z.Points V := Pi.mulSingle v z
  have hu : Z.embedAt V j u = axisAt j v (rationalPoints.map ((Z.localTorus v.val).embed (j v)) z) := by
    funext t
    change rationalPoints.map ((Z.localTorus t.val).embed (j t)) ((Pi.mulSingle v z : Z.Points V) t) =
      (Pi.mulSingle v (rationalPoints.map ((Z.localTorus v.val).embed (j v)) z) :
        G.ComponentPoints V j) t
    by_cases h : t = v
    · subst t; rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,map_one]
  have hχ : ζ.onPlaces V u = ζ.localCharacter v.val z := by
    change ∏ t : V, ζ.localCharacter t.val ((Pi.mulSingle v z : Z.Points V) t) = _
    rw [Finset.prod_eq_single v]
    · rw [Pi.mulSingle_eq_same]
    · intro t _ ht; rw [Pi.mulSingle_eq_of_ne ht,map_one]
    · simp
  rw [← hu,he,hχ,Units.val_inv_eq_inv_val]

/-- Manufacture the equivariant indicator without assuming unramifiedness on
the original transfer level. The nonzero slice provides the normalization. -/
theorem Level.local_test (L : Level j g) (he : Central ζ j g) (Lv : TransferLevels G)
    (p : FinitePlace F) (hv : Sum.inr p ∈ V) (x : G.ComponentPoints V j) (hx : g x ≠ 0) :
    let v : V := ⟨Sum.inr p,hv⟩
    let B := Lv.tests ζ (.inr p)
    ∃ t : B.Test, (∀ k ∈ L.H v, B.eval (j v) (x v * k) t = 1) ∧
      ∀ y, B.eval (j v) y t ≠ 0 → y ∈ cell (B.embed (j v)) (L.H v) (x v) := by
  let v : V := ⟨Sum.inr p,hv⟩
  let B := Lv.tests ζ (.inr p)
  let a := axisAt j v
  let f := fun y : Factor j v => g (x * a ((x v)⁻¹ * y))
  let d : B.Z →* Factor j v := B.embed (j v)
  have cent (z : B.Z) (y : Factor j v) : Commute (d z) y := B.central (j v) z y
  have hc (z : B.Z) (y : Factor j v) : f (d z * y) = ((B.χ z)⁻¹ : ℂˣ).val * f y := by
    have comm : x * a (d z) = a (d z) * x := by
      funext w
      simp only [Pi.mul_apply]
      by_cases h : w = v
      · subst w
        change x v * (Pi.mulSingle v (d z) : G.ComponentPoints V j) v =
          (Pi.mulSingle v (d z) : G.ComponentPoints V j) v * x v
        rw [Pi.mulSingle_eq_same]
        exact (cent z _).eq.symm
      · have e : a (d z) w = 1 := Pi.mulSingle_eq_of_ne h (d z)
        rw [e,mul_one,one_mul]
    unfold f
    rw [← mul_assoc,← (cent z (x v)⁻¹).eq,mul_assoc,map_mul,← mul_assoc,comm,mul_assoc]
    exact he.axis v z _
  have hp (y k) (hk : k ∈ L.H v) : f (y * k) = f y := by
    unfold f
    rw [← mul_assoc,map_mul,← mul_assoc]
    exact L.period p hv hk _
  have hn : f (x v) ≠ 0 := by simpa [f] using hx
  obtain ⟨u,hu,ho,hs⟩ := normalized_cell d B.χ (L.H v) (L.op v) (L.compact p hv)
    f hc hp (x v) hn
  let t : B.Test := Function.update 0 (j v) (⟨u,hu⟩ : B.componentTests (j v))
  have ht (y) : B.eval (j v) y t = u y := by
    change (Function.update (0 : B.Test) (j v) (⟨u,hu⟩ : B.componentTests (j v)) (j v)).val y = _
    rw [Function.update_self]
  refine ⟨t,fun k hk => (ht _).trans (ho k hk),fun y hy => hs y ?_⟩
  rwa [← ht]

end Langlands.Stabilization.Ordinary.RealizedTests.Lift
